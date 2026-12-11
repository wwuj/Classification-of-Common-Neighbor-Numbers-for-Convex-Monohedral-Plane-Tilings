# Load and verify the electronic appendix with the Julia 1.11 standard library.
module AppendixData

import Pkg
using Logging: with_logger, NullLogger
using SHA: sha256
export data_root, read_json

# Some restricted environments report a temporary path that has not been created.
# Matrix generators can use the working directory in that case.
function scratch_parent()
    parent = with_logger(tempdir, NullLogger())
    return isdir(parent) ? parent : pwd()
end

const MANIFEST = "MANIFEST.sha256"
const MANIFEST_SHA256 = "e3e2825dd1bc63ec457d21827e6fa4e8c9c50dc268fcc9ba65eaa6e25a0bd4ae"
const DATA_BYTES = 69_997_746
const DEFAULT_ARCHIVE = normpath(joinpath(@__DIR__, "..", "appendix", "computations.zip"))

"""Return the data directory. This function never creates files or directories."""
data_root() = abspath(get(ENV, "TILING_DATA", joinpath(@__DIR__, "data")))
sevenzip() = Pkg.PlatformEngines.exe7z()
checksum(path) = bytes2hex(open(sha256, path))

# JSON objects use String keys and JSON arrays use ordinary one-based Julia vectors.
_json_error(io, why) = throw(ArgumentError("JSON at byte $(position(io) + 1): $why"))
_json_byte(io) = eof(io) ? _json_error(io, "unexpected end of input") : read(io, UInt8)

function _json_space(io)
    while !eof(io) && peek(io, UInt8) in (0x20, 0x09, 0x0a, 0x0d)
        read(io, UInt8)
    end
end

function _json_hex4(io)
    digits = read(io, 4)
    length(digits) == 4 && all(b -> 0x30 <= b <= 0x39 || 0x61 <= b <= 0x66 || 0x41 <= b <= 0x46, digits) ||
        _json_error(io, "invalid Unicode escape")
    return parse(UInt32, String(digits); base = 16)
end

function _json_string(io)
    # The caller has consumed the opening quotation mark.
    out = IOBuffer()
    while true
        b = _json_byte(io)
        b == UInt8('"') && return String(take!(out))
        b >= 0x20 || _json_error(io, "unescaped control character")
        if b != UInt8('\\')
            write(out, b)
            continue
        end
        escape = _json_byte(io)
        if escape == UInt8('u')
            cp = _json_hex4(io)
            if 0xd800 <= cp <= 0xdbff
                _json_byte(io) == UInt8('\\') && _json_byte(io) == UInt8('u') ||
                    _json_error(io, "missing low surrogate")
                low = _json_hex4(io)
                0xdc00 <= low <= 0xdfff || _json_error(io, "invalid low surrogate")
                cp = 0x10000 + ((cp - 0xd800) << 10) + (low - 0xdc00)
            elseif 0xdc00 <= cp <= 0xdfff
                _json_error(io, "unpaired low surrogate")
            end
            write(out, Char(cp))
        else
            at = findfirst(==(Char(escape)), ('"', '\\', '/', 'b', 'f', 'n', 'r', 't'))
            isnothing(at) && _json_error(io, "invalid escape")
            write(out, ('"', '\\', '/', '\b', '\f', '\n', '\r', '\t')[at])
        end
    end
end

function _json_atom(io)
    start = position(io) - 1
    while !eof(io) && !(peek(io, UInt8) in (0x20, 0x09, 0x0a, 0x0d, 0x2c, 0x5d, 0x7d))
        read(io, UInt8)
    end
    count = position(io) - start
    seek(io, start)
    token = String(read(io, count))
    token == "true" && return true
    token == "false" && return false
    token == "null" && return nothing
    occursin(r"\A-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?\z", token) ||
        _json_error(io, "invalid number or literal")
    if occursin(r"[.eE]", token)
        f = tryparse(Float64, token)
        return !isnothing(f) && isfinite(f) ? f : parse(BigFloat, token)
    end
    i = tryparse(Int, token)
    return isnothing(i) ? parse(BigInt, token) : i
end

function _json_value(io)
    _json_space(io)
    opening = _json_byte(io)
    opening == UInt8('"') && return _json_string(io)
    opening in (UInt8('{'), UInt8('[')) || return _json_atom(io)
    object = opening == UInt8('{')
    result = object ? Dict{String,Any}() : Any[]
    closing = object ? UInt8('}') : UInt8(']')
    _json_space(io)
    if !eof(io) && peek(io, UInt8) == closing
        read(io, UInt8)
        return result
    end
    while true
        if object
            _json_byte(io) == UInt8('"') || _json_error(io, "expected a quoted key")
            key = _json_string(io)
            haskey(result, key) && _json_error(io, "duplicate object key")
            _json_space(io)
            _json_byte(io) == UInt8(':') || _json_error(io, "expected ':'")
            result[key] = _json_value(io)
        else
            push!(result, _json_value(io))
        end
        _json_space(io)
        sep = _json_byte(io)
        sep == closing && return result
        sep == UInt8(',') || _json_error(io, "expected ',' or closing delimiter")
        _json_space(io)
    end
end

function parse_json(bytes::Vector{UInt8})
    isvalid(String, bytes) || throw(ArgumentError("JSON is not valid UTF-8"))
    io = IOBuffer(bytes)
    result = _json_value(io)
    _json_space(io)
    eof(io) || _json_error(io, "trailing content")
    return result
end

"""Read a JSON file, optionally gzip-compressed. Object keys are strings and indices start at 1."""
function read_json(path::AbstractString)
    bytes = endswith(lowercase(path), ".gz") ?
        read(`$(sevenzip()) x -so -bd -tgzip -- $(abspath(path))`) : read(path)
    return parse_json(bytes)
end

zipmember(archive, name) = `$(sevenzip()) x -so -bd -tzip -spd -ssc -- $archive $name`

# 7-Zip reports member paths with the host's separator. Only authenticated
# manifest names are ever joined to a local directory, and extraction uses stdout.
function inventory(archive)
    listing = read(`$(sevenzip()) l -slt -ba -sccUTF-8 -tzip -- $archive`, String)
    sizes = Dict{String,Int}()
    for block in split(strip(replace(listing, "\r\n" => "\n")), "\n\n")
        fields = Dict(split(line, " = "; limit=2) for line in split(block, '\n') if occursin(" = ", line))
        name = replace(fields["Path"], '\\' => '/')
        haskey(sizes, name) && error("Duplicate appendix member: $name")
        fields["Folder"] == "-" || error("Unexpected directory member: $name")
        attributes = get(fields, "Attributes", "")
        linked = occursin(r"(^|\s)l[rwx-]", attributes) || occursin(r"^[A-Z_]*L[A-Z_]*(\s|$)", lstrip(attributes))
        (linked || haskey(fields, "Symbolic Link") || haskey(fields, "Hard Link")) &&
            error("Unexpected link member: $name")
        sizes[name] = parse(Int, fields["Size"])
    end
    get(sizes, MANIFEST, -1) == 4138 || error("Missing or incorrect appendix manifest")
    manifest = read(zipmember(archive, MANIFEST))
    bytes2hex(sha256(manifest)) == MANIFEST_SHA256 || error("Manifest does not match this edition")
    expected = Dict{String,String}()
    for line in split(chomp(String(manifest)), '\n')
        digest, name = split(line, "  "; limit=2)
        # Only this edition's pinned manifest can authorize output paths.
        all(p -> occursin(r"^[A-Za-z0-9][A-Za-z0-9_.-]*$", p), split(name, '/')) ||
            error("Invalid name in appendix manifest: $name")
        expected[name] = digest
    end
    delete!(sizes, MANIFEST)
    keys(sizes) == keys(expected) || error("Missing or unlisted appendix member")
    sum(values(sizes)) == DATA_BYTES || error("Unexpected total uncompressed size")
    return expected
end

# libuv reports symbolic links on both platforms. Windows can also redirect
# directories using reparse points that do not appear as ordinary symlinks.
function isredirect(path)
    islink(path) && return true
    @static if Sys.iswindows()
        attr = ccall((:GetFileAttributesW, "kernel32"), stdcall, UInt32, (Cwstring,), path)
        return attr != typemax(UInt32) && (attr & 0x0400) != 0
    else
        return false
    end
end

function safe_path(path; directory=false)
    parent = dirname(path)
    parent != path && safe_path(parent; directory=true)
    isredirect(path) && error("Refusing linked destination: $path")
    if ispath(path) && !(directory ? isdir(path) : isfile(path))
        error("Unexpected destination type: $path")
    end
    return path
end

function check_archive(archive, expected, staging=nothing)
    for (name, digest) in expected
        command = zipmember(archive, name)
        if isnothing(staging)
            actual = bytes2hex(open(sha256, command))
        else
            file = joinpath(staging, split(name, '/')...)
            mkpath(dirname(file))
            open(file, "w") do io
                run(pipeline(command; stdout=io))
            end
            actual = checksum(file)
        end
        actual == digest || error("Checksum mismatch in appendix: $name")
    end
end

function process(mode, path)
    mode in ("install", "check") || error("Unknown appendix operation: $mode")
    archive = abspath(path)
    expected = inventory(archive)
    root = safe_path(data_root(); directory=true)
    localpath(name) = safe_path(joinpath(root, split(name, '/')...))
    for name in keys(expected)
        localpath(name)
    end
    if mode == "check"
        check_archive(archive, expected)
        for (name, digest) in expected
            dest = localpath(name)
            isfile(dest) && checksum(dest) == digest || error("Missing or incorrect local data: $name")
        end
        println("Verified the archive and all $(length(expected)) installed data files.")
        return
    end
    # Stage on the destination filesystem. Validate every member before replacing any data.
    parent = root
    while !isdir(parent)
        parent = dirname(parent)
    end
    mktempdir(parent) do staging
        check_archive(archive, expected, staging)
        changed = 0
        for (name, digest) in expected
            dest = localpath(name)
            isfile(dest) && checksum(dest) == digest && continue
            mkpath(dirname(dest))
            Base.Filesystem.rename(joinpath(staging, split(name, '/')...), dest)
            changed += 1
        end
        println("Verified $(length(expected)) data files. Installed or restored $changed.")
    end
end

end # module AppendixData

if abspath(PROGRAM_FILE) == @__FILE__
    if length(ARGS) == 1 && only(ARGS) in ("--help", "-h", "help")
        println("Usage: julia appendix.jl install|check [computations.zip]")
        println("The default archive is ../appendix/computations.zip relative to this program.")
        exit(0)
    end
    if !(length(ARGS) in (1, 2) && ARGS[1] in ("install", "check"))
        println(stderr, "Usage: julia appendix.jl install|check [computations.zip]")
        exit(2)
    end
    try
        AppendixData.process(ARGS[1], get(ARGS, 2, AppendixData.DEFAULT_ARCHIVE))
    catch err
        err isa InterruptException && rethrow()
        println(stderr, "appendix.jl: ", sprint(showerror, err))
        exit(1)
    end
end
