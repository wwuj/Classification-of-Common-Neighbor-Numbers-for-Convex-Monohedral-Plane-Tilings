#!/usr/bin/env julia
# Reconstruct and verify the nonright and right triangle branches.
if !isdefined(@__MODULE__, :AppendixData)
    include(joinpath(@__DIR__, "appendix.jl"))
end

module NonrightBranches

using ..AppendixData: data_root

# Candidate angles, tile profiles, contact segments, and angle fans.
const Angle = NTuple{3,Rational{Int}}
const Star = NTuple{4,Int}
const CutWord = Tuple{Vararg{Int}}

const STARS = [(a,b,q-t-a-b,t) for t in 0:1 for q in (t == 0 ? 3 : 4):(11-t)
               for a in 0:(q-t) for b in 0:(q-t-a)]
relation(s) = ntuple(i -> s[i] - (2-s[4]), 3)
degree(s::Star) = sum(s)
tipcode(q, t) = 2q + t
degree(code::Int) = code ÷ 2
cross(u,v) = (u[2]*v[3]-u[3]*v[2], u[3]*v[1]-u[1]*v[3], u[1]*v[2]-u[2]*v[1])
dot(u,v) = sum(u[i]*v[i] for i in eachindex(u))

function primitive(w)
    d = gcd(w...)
    iszero(d) && return w
    sign_first = sign(w[findfirst(!iszero, w)])
    return map(x -> sign_first * (x ÷ d), w)
end

const ANGLE_ROWS = sort!(unique(primitive(w) for s in STARS for w in (relation(s),)
                                if minimum(w) < 0 < maximum(w)))

# Two independent angle equations pick an isolated ordered triangle.
function isolated_angles()
    points = Set{Angle}()
    for (i, u) in pairs(ANGLE_ROWS), v in @view ANGLE_ROWS[i+1:end]
        w = cross(u,v)
        (minimum(w) > 0 || maximum(w) < 0) || continue
        a = map(x -> 180x // sum(w), w)
        issorted(a) && !in(90, a) && push!(points, a)
    end
    return sort!(collect(points))
end

struct Profile
    tips::NTuple{3,Int}
    cuts::CutWord
end

function cut_words(degrees)
    words = [CutWord[] for _ in 0:8]
    function visit(word, weight, start)
        push!(words[weight+1], word)
        for j in start:length(degrees)
            q = degrees[j]
            extended = weight+q-2
            extended <= 8 && visit((word...,q), extended, j)
        end
    end
    visit((), 0, 1)
    return words
end

function make_profiles(stars)
    choices(i) = sort!(unique(tipcode(degree(s),s[4]) for s in stars if s[i] > 0))
    t1,t2,t3 = map(choices, (1,2,3))
    marks = sort!(unique(degree(s) for s in stars if s[4] == 1))
    words = cut_words(marks)
    return [Profile((a,b,c), word) for a in t1 for b in t2 for c in t3
            for remaining in (17-degree(a)-degree(b)-degree(c),)
            if 0 <= remaining <= 8 for word in words[remaining+1]]
end

function all_uncut_star_possible(s, profiles, side_classes)
    # Only invoked at full vertices where all incident tiles have no cuts.
    # Radial sides must exactly match. Their equal length classes occur in pairs.
    stubs = zeros(Int,3)
    q = degree(s)
    for r in 1:3
        s[r] == 0 && continue
        for side in 1:3
            side == r || (stubs[side_classes[side]] += s[r])
        end
        if isodd(q)
            # Along a full uncut star, remote degrees alternate with fixed sum.
            # On an odd cycle they are all (17-q)/2.
            far = (17-q) ÷ 2
            any(p -> p.tips[r] == tipcode(q,0) &&
                     all(j -> j == r || degree(p.tips[j]) == far, 1:3),
                profiles) || return false
        end
    end
    return all(iseven,stubs)
end

function prune(stars, classes)
    while true
        profiles = make_profiles(stars)
        isempty(profiles) && return stars, profiles
        tips = ntuple(i -> Set(p.tips[i] for p in profiles), 3)
        cut_tips = ntuple(i -> Set(p.tips[i] for p in profiles if !isempty(p.cuts)), 3)
        marks = Set(q for p in profiles for q in p.cuts)
        keep = filter(stars) do s
            q = degree(s)
            t = s[4]
            site = tipcode(q,t)
            all(i -> s[i] == 0 || site in tips[i], 1:3) || return false
            t == 1 && return q in marks
            any(i -> s[i] > 0 && site in cut_tips[i], 1:3) && return true
            return all_uncut_star_possible(s, profiles, classes)
        end
        length(keep) == length(stars) && return stars, profiles
        stars = keep
    end
end


const Seam = NTuple{8,Int}
const Ray = NTuple{5,Int}
const Sector = NTuple{3,Int}
const SideWord = Tuple{Int,Int,Int,Tuple{Vararg{Int}}}
const BOUNDS_SCALE = 10^12
const INDEPENDENT_EXCEPTIONS = ((20//1,40//1,120//1),(180//7,360//7,720//7))

function series_bounds(x, kind)
    term = x
    value = zero(x)
    for k in 0:23
        value += term
        term *= kind == :sin ? -x*x/((2k+2)*(2k+3)) : -x*x*(2k+1)/(2k+3)
    end
    return minmax(value,value+term)
end

# Machin's formula and alternating series enclose pi and the sine of each
# angle. Scale lengths only after enclosing them with rational arithmetic.
const PI_BOUNDS = let
    a,b = series_bounds(big(1)//5,:atan)
    c,d = series_bounds(big(1)//239,:atan)
    (16a-4d,16b-4c)
end

function sin_enclosure(a)
    a == 0 && return (0,0)
    a == 90 && return (BOUNDS_SCALE,BOUNDS_SCALE)
    t = min(a,180-a)
    lo,hi = PI_BOUNDS .* (t/180)
    lower = series_bounds(lo,:sin)[1]
    upper = hi < PI_BOUNDS[1]/2 ? series_bounds(hi,:sin)[2] : one(hi)
    return floor(Int,lower*BOUNDS_SCALE), ceil(Int,upper*BOUNDS_SCALE)
end

function length_bounds(a,b)
    return ntuple(3) do i
        p,q = minmax(a[i],b[i])
        x,y = sin_enclosure(p),sin_enclosure(q)
        (min(x[1],y[1]), p <= 90 <= q ? BOUNDS_SCALE : max(x[2],y[2]))
    end
end

side_roles(i) = (mod1(i+1,3),mod1(i+2,3))
const TRIANGLE_SIDES = ntuple(side_roles,3)

# Admissible pairs of true-corner or straight-angle roles at the contact end.
function edge_data(stars::Vector{T},flat) where T
    endpoints = Dict{Int,Vector{T}}()
    for s in stars
        push!(get!(endpoints,tipcode(sum(s),last(s)),T[]),s)
    end
    has_pair(k,a,b) = !(a == b == 0) && any(get(endpoints,k,T[])) do s
        s[a == 0 ? flat : a] >= 1+(a==b) && s[b == 0 ? flat : b] >= 1
    end
    return has_pair
end

reverse_seam(s::Seam) = (s[2],s[1],s[3],s[5],s[4],s[6],s[8],s[7])
swap_banks(s::Seam) = (s[1],s[2],s[6],s[7],s[8],s[3],s[4],s[5])

function signed_seam(s::Seam)
    own = min(s,reverse_seam(s))
    opp = swap_banks(s)
    opposite = min(opp,reverse_seam(opp))
    return min(own,opposite), sign(Int(own > opposite)-Int(own < opposite))
end


function radial(qt,i,r,j,u)
    a,b = minmax((i,r),(j,u))
    return (qt,a...,b...)
end

function direction_parities(a)
    units = a ./ 180
    m = lcm(denominator.(units)...)
    isodd(m) && return (0,0,0)
    return (Int(units[2]*m)%2,Int(units[1]*m)%2,0)
end

internal_cross(k::Ray,p) = k[3] != 0 && k[5] != 0 && p[k[2]] != p[k[4]]

function minimum_relation(bounds,i; bound=32)
    j,k = filter(!=(i),1:3)
    for n in 2:bound, a in 1:n-1, b in 0:n-a
        c = n-a-b
        lo = a*bounds[i][1]-b*bounds[j][2]-c*bounds[k][2]
        hi = a*bounds[i][2]-b*bounds[j][1]-c*bounds[k][1]
        lo <= 0 <= hi && return n
    end
    return bound+1
end

function trace_charge(rays,i)
    sources,flips = 0,0
    for k in rays
        (k[2] == i) == (k[4] == i) && continue
        if k[3] != 0 && k[5] != 0
            sources += 1
        else
            flips += 1
        end
    end
    return sources-Int(flips==1)
end

kind_pair(a,b) = 1 << (a+b-3)

function independent_trace_charge(cycle)
    source = zeros(Int,7)
    terminal = Int[]
    targets = 0
    for k in cycle
        u,v = k[2],k[4]
        if k[3] != 0 && k[5] != 0
            u == v && continue
            p = kind_pair(u,v)
            for mask in 1:7
                source[mask] += !iszero(p&mask)
            end
        else
            tangent = k[3] == 0 ? v : u
            push!(terminal,tangent)
            u == v || (targets |= kind_pair(u,v))
        end
    end
    if length(terminal) == 2 && terminal[1] != terminal[2]
        for mask in 1:7
            source[mask] -= !iszero(targets&mask)
        end
    end
    return source
end


function star_cycles(s, allowed,parities,sideroles)
    flat,epsilon = length(s),last(s)
    qt = tipcode(sum(s),epsilon)
    counts = [s...]
    # The last label is the single possible flat sector.
    root = last(findall(>(0),counts))
    choose(label) = if label == flat
        [(0,i,i) for i in eachindex(sideroles)]
    else
        a,b = findall(e->label in e,sideroles)
        [(label,a,b),(label,b,a)]
    end
    link(a::Sector,b::Sector) = radial(qt,a[3],a[1],b[2],b[1])
    outputs = Set{Tuple{Vararg{Ray}}}()
    path = Ray[]
    function close_cycle(first,prev,left,crossings)
        if left == 0
            k = link(prev,first)
            k in allowed && crossings+internal_cross(k,parities) <= epsilon &&
                push!(outputs,Tuple(sort([path;k])))
            return
        end
        for label in 1:flat
            counts[label] == 0 && continue
            counts[label] -= 1
            for next in choose(label)
                k = link(prev,next)
                k in allowed || continue
                changes = crossings+internal_cross(k,parities)
                changes <= epsilon || continue
                push!(path,k)
                close_cycle(first,next,left-1,changes)
                pop!(path)
            end
            counts[label] += 1
        end
    end
    counts[root] -= 1
    for first in choose(root)
        close_cycle(first,first,sum(s)-1,0)
    end
    return outputs
end

function side_configs(k::SideWord,bounds,has_pair,parities,sideroles)
    side,first_tip,last_tip,cuts = k
    n = length(sideroles)
    a,b = sideroles[side]
    sites = (first_tip,(tipcode(q,1) for q in cuts)...,last_tip)
    roles = (a,(0 for _ in cuts)...,b)
    function segment(j)
        x,y = sites[j],sites[j+1]
        p,q = roles[j],roles[j+1]
        return [(x,y,side,p,q,t,r,u) for t in 1:n for r in (0,sideroles[t]...)
                for u in (0,sideroles[t]...) if (r != u || r == 0) &&
                (!(iseven(x) || iseven(y)) || parities[side] == parities[t]) &&
                has_pair(x,p,r) && has_pair(y,q,u)]
    end
    function shape_possible(config)
        # Both corners on the opposing tile fix the segment length. A flat
        # opposing endpoint instead gives an open interval (0, its side length).
        fixed = ntuple(i -> count(s -> s[6] == i && s[7] != 0 && s[8] != 0,config),n)
        whole = ntuple(i -> count(s -> s[6] == i,config),n)
        lower(c) = sum(c[i]*(c[i] < 0 ? bounds[i][2] : bounds[i][1]) for i in 1:n)
        upper(c) = sum(c[i]*(c[i] < 0 ? bounds[i][1] : bounds[i][2]) for i in 1:n)
        a = ntuple(i -> Int(i == side)-fixed[i],n)
        if fixed == whole
            return lower(a) <= 0 <= upper(a)
        end
        b = ntuple(i -> whole[i]-Int(i == side),n)
        return upper(a) > 0 && upper(b) > 0
    end
    options = map(segment,1:length(sites)-1)
    return [p for p in Iterators.product(options...) if shape_possible(p)]
end

function distribute(p,sideroles::NTuple{N,Tuple{Int,Int}},valid) where N
    words = NTuple{N,SideWord}[]
    degrees = unique(collect(p.cuts))
    counts = [count(==(q),p.cuts) for q in degrees]
    prefix = SideWord[]
    function extend(side,word,remaining)
        a,b = sideroles[side]
        w = (side,p.tips[a],p.tips[b],word)
        if (side < N || remaining == 0) && valid(w)
            push!(prefix,w)
            if side == N
                push!(words,Tuple(prefix))
            else
                extend(side+1,(),remaining)
            end
            pop!(prefix)
        end
        for i in eachindex(degrees)
            counts[i] > 0 || continue
            counts[i] -= 1
            extend(side,(word...,degrees[i]),remaining-1)
            counts[i] += 1
        end
    end
    extend(1,(),length(p.cuts))
    return words
end

"""Read the thirteen cases in the order given by the nonright data directory."""
function read_cases(root::AbstractString)
    lines = readlines(joinpath(root, "cases.tsv"))
    header = "id\tratio\tncols\tnrows\tb\tloss\tdenominator"
    length(lines) == 14 && first(lines) == header ||
        error("Expected the cases.tsv header and thirteen data rows")
    cases = map(lines[2:end]) do line
        fields = split(line, '\t'; keepempty=true)
        length(fields) == 7 || error("Invalid cases.tsv row: $line")
        id, ratio, ncols, nrows, b, loss, denominator = fields
        return (id=parse(Int, id), ratio=String(ratio),
                ncols=parse(Int, ncols), nrows=parse(Int, nrows),
                b=parse(BigInt, b), loss=parse(BigInt, loss), denominator=parse(BigInt, denominator))
    end
    allunique(c.id for c in cases) || error("Duplicate certificate ID in cases.tsv")
    return cases
end

_cert_i32(io) = Int(ltoh(read(io, Int32)))
_cert_i64(io) = ltoh(read(io, Int64))

"""Recompute the integer dual bound of one little-endian coarse certificate."""
function read_certificate(path::AbstractString)
    open(path, "r") do stream
        ncols, nrows, nobj = _cert_i32(stream), _cert_i32(stream), _cert_i32(stream)
        ncols > 0 && nrows > 0 && 0 < nobj <= ncols || error("$path: invalid dimensions")
        # The last block contains the denominator and one signed multiplier per row.
        # Reading it first lets us evaluate each matrix term as it is decoded.
        matrix_end = filesize(stream) - 8 * (Int64(nrows) + 1)
        matrix_end >= 12 + 8 * Int64(nobj) + 12 * Int64(nrows) ||
            error("$path: truncated matrix or multiplier block")
        seek(stream, matrix_end)
        denominator = BigInt(_cert_i64(stream))
        denominator == 10^9 || error("$path: invalid denominator")
        weights = [_cert_i64(stream) for _ in 1:nrows]
        eof(stream) || error("$path: unexpected trailing bytes")

        seek(stream, 12)
        residual = Dict{Int,BigInt}()
        objective_columns = Int[]
        for _ in 1:nobj
            column, coeff = _cert_i32(stream), _cert_i32(stream)
            1 <= column <= ncols && coeff == -1 || error("$path: invalid objective term")
            push!(objective_columns, column)
            residual[column] = get(residual, column, 0) - denominator
        end
        sort!(objective_columns)
        cap_count = 0
        b = big(0)
        for row in 1:nrows
            position(stream) + 12 <= matrix_end || error("$path: truncated row $row")
            le, rhs, nterms = _cert_i32(stream), _cert_i32(stream), _cert_i32(stream)
            le in (0, 1) && rhs in (0, 1) && (le == 1 || rhs == 0) ||
                error("$path: invalid constraint type or right-hand side in row $row")
            nterms >= 0 && position(stream) + 8 * Int64(nterms) <= matrix_end ||
                error("$path: invalid term count in row $row")
            weight = BigInt(weights[row])
            le == 0 || weight <= 0 || error("$path: positive multiplier on inequality $row")
            b += rhs * weight
            cap_columns = Int[]
            for _ in 1:nterms
                column, coeff = _cert_i32(stream), _cert_i32(stream)
                1 <= column <= ncols || error("$path: invalid column in row $row")
                residual[column] = get(residual, column, 0) - weight * coeff
                if rhs == 1
                    coeff == 1 || error("$path: invalid coefficient in mass-cap row")
                    push!(cap_columns, column)
                end
            end
            if rhs == 1
                cap_count += 1
                sort!(cap_columns) == objective_columns ||
                    error("$path: mass-cap terms do not match the objective")
            end
        end
        position(stream) == matrix_end || error("$path: unexpected bytes after the last matrix row")
        cap_count == 1 || error("$path: expected exactly one mass-cap row")
        loss = 3 * sum(v -> max(0, -v), values(residual); init=big(0))
        b - loss > -denominator || error("$path: integer bound does not exclude unit tile mass")
        return (; ncols, nrows, b, loss, denominator)
    end
end

"""Verify one certificate against its cases.tsv record and return the exact bound."""
function verify_case(root::AbstractString, c::NamedTuple)
    path = joinpath(root, "proofs", "coarse-$(c.id).bin")
    result = read_certificate(path)
    result == (; c.ncols, c.nrows, c.b, c.loss, c.denominator) ||
        error("Archive result disagrees with cases.tsv for $(c.ratio) (coarse:$(c.id))")
    return merge(c, (bound=(result.b - result.loss) // result.denominator,))
end

function verify_case(root::AbstractString, id::Integer)
    cases = read_cases(root)
    index = findfirst(c -> c.id == id, cases)
    isnothing(index) && error("No certificate with ID $id in cases.tsv")
    return verify_case(root, cases[index])
end

"""Verify the complete file set and all thirteen integer certificates in TSV order."""
function verify_archives(root::AbstractString; io::IO=stdout)
    cases = read_cases(root)
    expected = Set("coarse-$(c.id).bin" for c in cases)
    Set(readdir(joinpath(root, "proofs"))) == expected ||
        error("Contents of the proofs directory disagree with cases.tsv")
    return map(cases) do c
        record = verify_case(root, c)
        println(io, "$(c.ratio) (coarse:$(c.id)): $(c.nrows) rows, $(c.ncols) columns, bound $(record.bound) > -1")
        return record
    end
end

# Sparse rows keep the original order of the integer terms (column, coefficient).
const Term = Tuple{Int,Int}

struct BalanceRow
    inequality::Bool
    rhs::Int
    terms::Vector{Term}
end

struct BalanceModel
    columns::Int
    objective::Vector{Term}
    rows::Vector{BalanceRow}
end

function add_term!(group, key, column, coefficient)
    iszero(coefficient) || push!(get!(group, key, Term[]), (column, coefficient))
end

function build_model(angles)
    stars = filter(s -> iszero(dot(relation(s), angles)), STARS)
    classes = ntuple(i -> findfirst(==(angles[i]), angles), 3)
    stars, profiles = prune(stars, classes)
    bounds = length_bounds(angles, angles)
    parities = direction_parities(angles)
    independent = angles in INDEPENDENT_EXCEPTIONS
    trace_sizes = independent ? (0,0,0) : ntuple(i -> minimum_relation(bounds,i)-2, 3)
    pairs = edge_data(stars, 4)
    configurations = Dict{SideWord,Vector}()
    function local_configs(word)
        return get!(configurations,word) do
            side_configs(word, bounds, pairs, parities, TRIANGLE_SIDES)
        end
    end

    indices = 0
    next_column() = (indices += 1)
    tile_mass = Term[]
    incidence = Dict{Tuple{Int,Int},Vector{Term}}()
    side_mass = Dict{SideWord,Vector{Term}}()
    matching = Dict{Seam,Vector{Term}}()
    rays = Dict{Ray,Vector{Term}}()
    trace_rows = [Term[] for _ in 1:(independent ? 7 : 3)]

    # Tile columns. Distinct distributions of the same cuts among sides are distinct records.
    valid(w) = !isempty(local_configs(w))
    for profile in profiles, sides in distribute(profile, TRIANGLE_SIDES, valid)
        x = next_column()
        push!(tile_mass, (x,1))
        for i in 1:3
            if trace_sizes[i] > 0 && !isempty(profile.cuts)
                push!(trace_rows[i], (x,-2length(profile.cuts)))
            end
            add_term!(incidence, (i,profile.tips[i]), x, 1)
            add_term!(side_mass, sides[i], x, 1)
        end
        for q in profile.cuts
            add_term!(incidence, (4,tipcode(q,1)), x, 1)
        end
    end
    isempty(tile_mass) && error("Local pruning eliminated every tile profile for $angles")

    # Side columns. Record the contact from both banks and the rays at its two ends.
    for (side, terms) in side_mass
        for config in local_configs(side)
            z = next_column()
            push!(terms, (z,-1))
            for segment in config
                key, sign = signed_seam(segment)
                add_term!(matching, key, z, sign)
                q1,q2,i,r1,r2,j,t1,t2 = segment
                add_term!(rays, radial(q1,i,r1,j,t1), z, 1)
                add_term!(rays, radial(q2,i,r2,j,t2), z, 1)
            end
        end
    end

    # Vertex columns. Each admissible cycle contributes its angle and ray incidences.
    for star in stars, cycle in star_cycles(star,keys(rays),parities,TRIANGLE_SIDES)
        y = next_column()
        for r in 1:4
            add_term!(incidence, (r,tipcode(sum(star),last(star))), y, -star[r])
        end
        if independent
            for (i,charge) in enumerate(independent_trace_charge(cycle))
                iszero(charge) || push!(trace_rows[i], (y,charge))
            end
        else
            for i in 1:3
                trace_sizes[i] == 0 && continue
                charge = trace_sizes[i]*trace_charge(cycle,i)
                iszero(charge) || push!(trace_rows[i], (y,charge))
            end
        end
        for ray in cycle
            add_term!(rays, ray, y, -2)
        end
    end

    rows = BalanceRow[]
    for group in (incidence,side_mass,matching,rays), terms in values(group)
        push!(rows, BalanceRow(false,0,terms))
    end
    push!(rows, BalanceRow(true,1,tile_mass))
    for terms in trace_rows
        isempty(terms) || push!(rows, BalanceRow(true,0,terms))
    end
    objective = [(j,-1) for (j,_) in tile_mass]
    return BalanceModel(indices, objective, rows)
end

function matrix_bytes(model)
    buffer = IOBuffer()
    integer(x) = write(buffer, htol(Int32(x)))
    function terms(entries)
        integer(length(entries))
        for (column, coefficient) in entries
            integer(column)
            integer(coefficient)
        end
    end
    integer(model.columns)
    integer(length(model.rows))
    terms(model.objective)
    for row in model.rows
        integer(row.inequality)
        integer(row.rhs)
        terms(row.terms)
    end
    return take!(buffer)
end

function build_case(case, candidates)
    ratio = parse.(Int, split(case.ratio, ':'))
    angles = Tuple(180n//sum(ratio) for n in ratio)
    candidates[case.id] == angles || error("Angle index $(case.id) does not match $(case.ratio)")
    return build_model(angles)
end

function rebuild_archives(root; selected=nothing)
    records = read_cases(root)
    if isnothing(selected)
        expected = Set("coarse-$(c.id).bin" for c in records)
        Set(readdir(joinpath(root,"proofs"))) == expected || error("Contents of the proofs directory disagree with cases.tsv")
    else
        records = filter(c -> c.id == selected, records)
        isempty(records) && error("Unknown nonright case ID $selected")
    end
    candidates = isolated_angles()
    for case in records
        model = build_case(case, candidates)
        bytes = matrix_bytes(model)
        path = joinpath(root, "proofs", "coarse-$(case.id).bin")
        open(path, "r") do io
            read(io,length(bytes)) == bytes || error("Geometry disagrees with archived matrix for $(case.ratio)")
        end
        verified = verify_case(root, case)
        println("$(case.ratio) (coarse:$(case.id)): geometric matrix rebuilt, exact bound $(verified.bound) > -1")
    end
end

# Optional fresh dual search on the very same integer model. The solver proposes
# multipliers; the resulting residual and loss bound are recomputed exactly.
function search_model(case_id; data=data_root())
    root = joinpath(data,"nonright")
    records = read_cases(root)
    selected = findfirst(c -> c.id == case_id, records)
    isnothing(selected) && error("Unknown nonright case ID $case_id")
    isnothing(Base.find_package("HiGHS")) && error("Install HiGHS.jl in the active Julia environment for search-nonright")
    highs = Base.require(@__MODULE__, :HiGHS)
    case = records[selected]
    model = build_case(case,isolated_angles())
    bound = Base.invokelatest(find_integer_dual,highs,model)
    println("$(case.ratio) (coarse:$(case.id)): freshly verified lower bound $bound > -1")
end

function find_integer_dual(highs, model)
    moi = highs.MOI
    opt = highs.Optimizer()
    moi.set(opt,moi.Silent(),true)
    moi.set(opt,moi.RawOptimizerAttribute("threads"),1)
    moi.set(opt,moi.RawOptimizerAttribute("time_limit"),10.0)
    vars = [first(moi.add_constrained_variable(opt,moi.GreaterThan(0.0))) for _ in 1:model.columns]
    affine(terms) = moi.ScalarAffineFunction([moi.ScalarAffineTerm(Float64(c),vars[j]) for (j,c) in terms],0.0)
    rowids = [moi.add_constraint(opt,affine(r.terms),r.inequality ? moi.LessThan(Float64(r.rhs)) : moi.EqualTo(Float64(r.rhs))) for r in model.rows]
    moi.set(opt,moi.ObjectiveFunction{moi.ScalarAffineFunction{Float64}}(),affine(model.objective))
    moi.set(opt,moi.ObjectiveSense(),moi.MIN_SENSE)
    moi.optimize!(opt)
    moi.get(opt,moi.TerminationStatus()) == moi.OPTIMAL || error("The solver did not return an optimal solution")
    denominator = BigInt(10)^9
    residual = zeros(BigInt,model.columns)
    for (j,c) in model.objective
        residual[j] += denominator*c
    end
    rhs = BigInt(0)
    for (row,id) in zip(model.rows,rowids)
        weight = round(BigInt,moi.get(opt,moi.ConstraintDual(),id)*Float64(denominator))
        row.inequality && weight > 0 && error("Positive multiplier on a <= row")
        rhs += weight*row.rhs
        for (j,c) in row.terms
            residual[j] -= weight*c
        end
    end
    lower = (rhs - 3sum(x -> max(-x,0),residual))//denominator
    lower > -1 || error("The proposed weights do not exclude unit tile mass (lower bound $lower)")
    return lower
end

end # module NonrightBranches

module RightBranches

import SHA
using ..AppendixData: data_root, read_json, scratch_parent

export run_all, run_model, generate_matrix, search_model

# Rows in the electronic appendix refer to the iteration order below. Keep
# the original order of tile types, vertices, edge matches and angle-fan paths.
const MODEL_KEYS = ("i1", "i2", "i3", "l2", "e36", "e38", "iso", "e18", "e15", "e25")
# The fixed acute angle is (numerator / denominator) times the right angle.
const EXCEPTIONAL_ANGLES = Dict("e36"=>(2,5), "e38"=>(3,7), "e18"=>(1,5),
                                "e15"=>(1,6), "e25"=>(2,7))
const LENGTH_DEN = 10^9

abstract type RightGeometry end
struct IntervalGeometry <: RightGeometry
    interval::Int
end
struct BoundaryGeometry <: RightGeometry end
struct IsoscelesGeometry <: RightGeometry end
struct FixedGeometry <: RightGeometry
    numerator::Int
    denominator::Int
    isolated::Int
    lower::NTuple{3,Int}
    upper::NTuple{3,Int}
end

function geometry_for(key)
    key == "l2" && return BoundaryGeometry()
    key == "iso" && return IsoscelesGeometry()
    key in ("i1","i2","i3") && return IntervalGeometry(parse(Int, last(key, 1)))
    haskey(EXCEPTIONAL_ANGLES,key) && return fixed_geometry(EXCEPTIONAL_ANGLES[key]...)
    throw(ArgumentError("unknown right-triangle model '$key'; choose from $(join(MODEL_KEYS, ", "))"))
end

mutable struct MatrixWriter
    io::IOStream
    rows::Int
    columns::Int
end

struct Term
    coefficient::Int32
    column::Int32
end

function new_column!(matrix::MatrixWriter)
    matrix.columns += 1
    return Int32(matrix.columns)
end

# The certificate wire format is the original row-major stream of signed 32-bit triples.
function emit_row!(matrix::MatrixWriter, terms)
    matrix.rows += 1
    row = htol(Int32(matrix.rows))
    for t in terms
        write(matrix.io, row, htol(t.column), htol(t.coefficient))
    end
end

function emit_incidence!(matrix, coefficients, columns)
    terms = (Term(v,x) for (v,x) in zip(coefficients,columns) if !iszero(v))
    emit_row!(matrix, terms)
end

const Tip=Tuple{Int,Int}
const Site=Tuple{Int,Int,Int}
const PairKey=Tuple{Tip,Tip}
const CutWord=Tuple{Vararg{Int}}
struct Profile
    tips::NTuple{3,Tip}
    cuts::NTuple{3,CutWord}
    whole_s::Bool
    whole_l::Bool
end

star_limit(::RightGeometry) = 10
star_limit(::IsoscelesGeometry) = 8
function admissible_star(::RightGeometry,q,t,r,p,a)
    return a==p && p+r+2t==4
end
function admissible_star(g::FixedGeometry,q,t,r,p,a)
    return (a-p)*g.numerator+(p+r+2t)*g.denominator==4g.denominator &&
           !(t==1 && q>8) && !(q==10 && r>0)
end
admissible_star(::IsoscelesGeometry,q,t,r,p,a) = 2r+p+a+4t==8

# Enumerate admissible vertex stars by degree, number of straight angles and corner multiplicities.
function make_stars(g)
    stars=Vector{Vector{Site}}()
    for q in 3:star_limit(g),t in 0:1,r in 0:q-t,p in 0:q-t-r
        a=q-t-r-p
        admissible_star(g,q,t,r,p,a) || continue
        s=Site[]
        for (role,n) in enumerate((r,p,a,t))
            append!(s,fill((q,t,role),n))
        end
        push!(stars,s)
    end
    stars
end

max_cut_count(::RightGeometry) = 6
max_cut_count(::IsoscelesGeometry) = 2
max_cut_degree(::RightGeometry) = 5
max_cut_degree(::FixedGeometry) = 8

function match_flags(g::RightGeometry,r,p,a,s,l,h)
    length(s)<=1 || return nothing
    !isempty(s) && min(r[2],p[2])==0 && return nothing
    ncut=(length(s),length(l),length(h))
    full_ends=(2-r[2]-p[2],2-r[2]-a[2],2-p[2]-a[2])
    if g isa IntervalGeometry
        for i in 2:3
            if ncut[i]>0 && !positive_length(g,(side_lengths(g)[i].-(ncut[i]-1+full_ends[i],0,0))...)
                return nothing
            end
        end
    elseif g isa FixedGeometry
        for i in 1:3
            if ncut[i]>0 && (g.upper[i]<LENGTH_DEN*(ncut[i]-1+full_ends[i]) || (i==g.isolated && full_ends[i]>0))
                return nothing
            end
        end
    else
        !isempty(h) && min(p[2],a[2])==0 && return nothing
        if g isa IsoscelesGeometry
            (length(l)>1 || (!isempty(l) && min(r[2],a[2])==0)) && return nothing
        end
    end
    require_short = full_ends[1]==2 || (full_ends[1]>0 && (g isa IsoscelesGeometry || (g isa FixedGeometry && g.isolated==1)))
    require_long = full_ends[2]==2 || (full_ends[2]>0 && (g isa Union{BoundaryGeometry,IsoscelesGeometry} || (g isa FixedGeometry && g.isolated==2)))
    options(word, required) = !isempty(word) ? (false,) : required ? (true,) : (false,true)
    return options(s,require_short), options(l,require_long)
end

# Enumerate a tile's three tips, ordered edge cut words and whole-edge matches.
function make_profiles(g,stars)
    sites=sort!(unique(vcat(stars...)))
    tips(j)=[(q,t) for (q,t,role) in sites if role==j]
    words=CutWord[()]
    for n in 1:max_cut_count(g), cs in Iterators.product(ntuple(_->3:max_cut_degree(g),n)...)
        sum(cs)-2n<=6 || continue
        any(i->cs[i]==cs[i+1]==3,1:(n-1)) && continue
        push!(words,cs)
    end
    w(word)=sum(x->x-2,word;init=0)
    wgroups=Dict(k=>filter(cs->w(cs)==k,words) for k in 0:6)
    profiles=Profile[]
    for r in tips(1),p in tips(2),a in tips(3)
        rem=17-r[1]-p[1]-a[1]
        rem>=0 || continue
        for ws in 0:rem, wl in 0:(rem-ws)
            for s in wgroups[ws], l in wgroups[wl], h in wgroups[rem-ws-wl]
                flags=match_flags(g,r,p,a,s,l,h)
                isnothing(flags) && continue
                for hs in flags[1], hl in flags[2]
                    push!(profiles,Profile((r,p,a),(s,l,h),hs,hl))
                end
            end
        end
    end
    profiles,sites
end

# Balance the two orientations of a whole edge, including equal endpoint types.
function bond!(m,profiles,vars,stars,side,r1,r2)
    groups=Dict{PairKey,Vector{Int32}}()
    for (p,x) in zip(profiles,vars)
        whole=side==1 ? p.whole_s : side==2 ? p.whole_l : isempty(p.cuts[3])
        whole || continue
        push!(get!(groups,(p.tips[r1],p.tips[r2]),Int32[]), x)
    end
    can_pair(t,i,j)=any(s -> count(==((t...,i)),s)>=1+(i==j) && (t...,j) in s,stars)
    small=Set((isless(b,a) ? (b,a) : (a,b)) for (a,b) in keys(groups))
    for (a,b) in sort!(collect(small))
        forward=get(groups,(a,b),Int32[])
        back=get(groups,(b,a),Int32[])
        ss=can_pair(a,r1,r1)&&can_pair(b,r2,r2)
        ss_rev=can_pair(b,r1,r1)&&can_pair(a,r2,r2)
        swap=can_pair(a,r1,r2)&&can_pair(b,r1,r2)
        first=[Term(1,x) for x in forward]
        second=[Term(1,x) for x in back]
        if ss
            x=new_column!(m)
            push!(first,Term(-2,x))
        end
        if a!=b && ss_rev
            x=new_column!(m)
            push!(second,Term(-2,x))
        end
        if swap
            x=new_column!(m)
            push!(first,Term(a==b ? -2 : -1,x))
            a==b || push!(second,Term(-1,x))
        end
        emit_row!(m,first)
        a==b || emit_row!(m,second)
    end
end

const PPort=NTuple{3,Int}
const Germ=Tuple{Int,Tip,Tip,CutWord,CutWord,Bool,Bool}
const FlatType=Tuple{Int,Tip,Tip,CutWord,Int}
const IState=Tuple{Int,PPort,Int,Int}
const TState=Tuple{Int,Int,PPort,Int,Int,Int}
const IStep=Tuple{IState,IState,Germ}
const TStep=Tuple{TState,TState,Germ,Int}
const INCIDENT=((1,2),(1,3),(2,3))
const SIDEROLES=((1,2),(1,3),(2,3))
const CROSSING=((1,2),(2,1),(1,3),(3,1),(2,3),(3,2))
farrole(s,r)=sum(SIDEROLES[s])-r
mateport(p)=p[1]<=3 ? p : (iseven(p[1]) ? p[1]+1 : p[1]-1,p[2],p[3])
isolated_side(::RightGeometry) = 3
isolated_side(::IntervalGeometry) = 0
isolated_side(g::FixedGeometry) = g.isolated

phasechange(::RightGeometry,p) = p[1]>=6
phasechange(g::FixedGeometry,p) = p[1]>3 && g.isolated in CROSSING[p[1]-3]
angle_units(::RightGeometry) = (2,1,1)
angle_units(g::FixedGeometry) = (g.denominator,g.denominator-g.numerator,g.numerator)
full_root(g::RightGeometry,q,p) = g isa IntervalGeometry || q<=4 || p[1]==3
function full_root(g::FixedGeometry,q,p)
    return q*angle_units(g)[4-g.isolated]==4g.denominator || p[1]==g.isolated
end
function typecode(a,b)
    lo,hi=minmax(a,b)
    c=(lo,hi)==(1,2) ? 4 : (lo,hi)==(1,3) ? 6 : 8
    c+(a>b)
end
function tilegerm(p,j)
    a,b=INCIDENT[j]
    (j,p.tips[farrole(a,j)],p.tips[farrole(b,j)],p.cuts[a],p.cuts[b],
        a==1 ? p.whole_s : p.whole_l,b==2 ? p.whole_l : isempty(p.cuts[b]))
end
first_from(cs,s,r)=r==SIDEROLES[s][1] ? first(cs) : last(cs)
function ports(shape,g,j,isord)
    s=INCIDENT[g[1]][j]
    tip,cut,whole=g[1+j],g[3+j],g[5+j]
    whole && return [(s,tip...)]
    out=PPort[]
    for k in 1:3
        (k==s || (shape isa IsoscelesGeometry && max(k,s)<3)) && continue
        isord && isolated_side(shape) in (k,s) && continue
        if k>s
            isempty(cut) && tip[2]==1 && push!(out,(typecode(s,k),tip...))
        elseif !isempty(cut)
            enough_room(shape,s,k,length(cut)-1) || continue
            push!(out,(typecode(s,k),first_from(cut,s,g[1]),1))
        end
    end
    out
end

function germgroups(ps,x,q,t)
    groups=Dict{Germ,Vector{Term}}()
    for (p,v) in zip(ps,x), j in 1:3
        p.tips[j]==(q,t) || continue
        g=tilegerm(p,j)
        push!(get!(groups,g,Term[]),Term(1,v))
    end
    groups
end
function flatgroups(ps,x,q)
    groups=Dict{FlatType,Vector{Term}}()
    for (p,v) in zip(ps,x), (i,cs) in enumerate(p.cuts), (j,k) in enumerate(cs)
        q==k || continue
        a,b=SIDEROLES[i]
        f=(i,p.tips[a],p.tips[b],cs,j)
        push!(get!(groups,f,Term[]),Term(1,v))
    end
    groups
end
sitecode(q,t)=2q+t
function addseam!(flux,v,near,far,s1,a1,a2,s2,b1,b2)
    first=(s1,a1,a2)
    second=(s2,b1,b2)
    a,b=minmax(first,second)
    fwd=(near,far,a...,b...)
    a,b=minmax((s1,a2,a1),(s2,b2,b1))
    rev=(far,near,a...,b...)
    fwd==rev && return
    key=min(fwd,rev)
    push!(get!(flux,key,Term[]),Term(fwd<rev ? 1 : -1,v))
end
function internal!(flux,v,q,t,p,a,b)
    code,k,tag=p
    near,far=sitecode(q,t),sitecode(k,tag)
    if code<=3
        addseam!(flux,v,near,far,code,a,farrole(code,a),code,b,farrole(code,b))
    else
        h,s=CROSSING[code-3]
        addseam!(flux,v,near,far,s,a,s<h ? farrole(s,a) : 4,h,b,h<s ? farrole(h,b) : 4)
    end
end
tangent_type(md)=(md+2)÷3
relation(md)=mod(md-1,3)+1
function external!(flux,v,q,f,md,r,i)
    kind,cap1,cap2,cs,j=f
    side=tangent_type(md)
    k=relation(md)
    cap=i==1 ? cap1 : cap2
    next=k==3 ? sitecode(cs[j+(i==1 ? -1 : 1)],1) : sitecode(cap...)
    addseam!(flux,v,sitecode(q,1),next,
        kind,4,k==3 ? 4 : SIDEROLES[kind][i],side,r,k==1 ? 4 : farrole(side,r))
end
function field!(flux,v,key,sgn)
    push!(get!(flux,key,Term[]),Term(sgn,v))
end
function longfield!(flux,v,mode,side,r,cap,othercap,cs,neighbour,sgn)
    key=(10,mode,side,r,sitecode(cap...),sitecode(othercap...),cs,neighbour)
    field!(flux,v,key,sgn)
end
function shortfield!(flux,v,q,t,g,side,other,nearflat,farflat)
    r=g[1]
    u=(p=2q+t,a=sitecode(g[2]...),b=sitecode(g[3]...))
    tips=r==1 ? (u.p,u.a,u.b) : r==2 ? (u.a,u.p,u.b) : (u.a,u.b,u.p)
    if r==SIDEROLES[side][1]
        field!(flux,v,(11,tips...,side,other,nearflat,farflat),1)
    else
        field!(flux,v,(11,tips...,side,other,farflat,nearflat),-1)
    end
end
function ginside!(flux,v,q,t,g,p)
    p[1]>3 || return
    side,other=CROSSING[p[1]-3]
    if side<other
        shortfield!(flux,v,q,t,g,side,other,0,1)
    else
        j=findfirst(==(side),INCIDENT[g[1]])
        far=g[1+j]
        longfield!(flux,v,2,side,g[1],(q,t),far,g[j+3],other,-1)
    end
end
function goutside!(flux,v,q,f,md,g,i)
    kind,c1,c2,cs,idx=f
    side=tangent_type(md)
    k=relation(md)
    cap,ocap=i==1 ? (c1,c2) : (c2,c1)
    j=findfirst(==(side),INCIDENT[g[1]])
    if k<=2
        longfield!(flux,v,k,kind,SIDEROLES[kind][i],cap,ocap,cs,side,1)
    end
    if k==1
        longfield!(flux,v,1,side,g[1],(q,1),g[j+1],g[j+3],kind,-1)
    elseif k==2
        shortfield!(flux,v,q,1,g,side,kind,1,0)
    else
        shortfield!(flux,v,q,1,g,side,kind,1,1)
        a,b=sitecode(c1...),sitecode(c2...)
        r1,r2=g[1],farrole(side,g[1])
        if i==2
            field!(flux,v,(12,kind,a,b,cs,idx,side,r1,r2),1)
        else
            field!(flux,v,(12,kind,a,b,cs,idx-1,side,r2,r1),-1)
        end
    end
end

function seedlabel(g,p,q)
    p[1]<=3 || return 0
    q+g[2][1]+g[3][1]==17 || return 0
    j=findfirst(==(p[1]),INCIDENT[g[1]])
    1+g[4-j][2]
end
function seedpair!(flux,v,q,t,p,r1,a,r2,b)
    s,k,tag=p
    s<=3 && max(a,b)>0 || return
    i,j=sitecode(q,t),sitecode(k,tag)
    t1=(r1,farrole(s,r1),a)
    t2=(r2,farrole(s,r2),b)
    x,y=minmax(t1,t2)
    fwd=(13,s,i,j,x...,y...)
    x,y=minmax((t1[2],t1[1],a),(t2[2],t2[1],b))
    rev=(13,s,j,i,x...,y...)
    fwd==rev || field!(flux,v,min(fwd,rev),fwd<rev ? 1 : -1)
end

function germports(shape,groups,isord)
    neigh=Dict{PPort,Vector{Tuple{PPort,Germ}}}()
    incoming=Dict{PPort,Vector{Tuple{Germ,Int}}}()
    outgoing=Tuple{PPort,Germ,Int}[]
    for g in sort!(collect(keys(groups))), j in 1:2
        us=ports(shape,g,j,isord)
        vs=ports(shape,g,3-j,isord)
        for u in us
            push!(get!(incoming,u,Tuple{Germ,Int}[]),(g,3-j))
            for v in vs
                push!(get!(neigh,u,Tuple{PPort,Germ}[]),(mateport(v),g))
            end
        end
        for v in vs
            push!(outgoing,(mateport(v),g,j))
        end
    end
    neigh,incoming,outgoing
end
# At an ordinary vertex, join angle germs into closed fans of total angle 2π.
# Build reachable states, prune backward from the target, then emit conservation rows.
function ordflow!(shape,m,ps,x,q,flux)
    angles=angle_units(shape)
    target=4angles[1]
    groups=germgroups(ps,x,q,0)
    neigh,_,_=germports(shape,groups,true)
    arc=0
    for root in sort!([p for p in keys(neigh) if full_root(shape,q,p)])
        side=root[1]<=3 ? root[1] : CROSSING[root[1]-3][2]
        for r0 in SIDEROLES[side], b0 in (root[1]<=3 ? (0:2) : (0:0))
            v0=(0,root,r0,b0)
            vend=(target,root,r0,b0)
            prev=Set{IState}([v0])
            steps=Vector{IStep}[]
            for i in 1:q
                here=IStep[]
                next=Set{IState}()
                for u in prev, (e,g) in get(neigh,u[2],Tuple{PPort,Germ}[])
                    a=u[1]+angles[g[1]]
                    a+angles[3]*(q-i)<=target<=a+angles[1]*(q-i) || continue
                    v=(a,e,g[1],seedlabel(g,mateport(e),q))
                    i==q && v!=vend && continue
                    push!(here,(u,v,g))
                    push!(next,v)
                end
                push!(steps,here)
                prev=next
            end
            good=Set{IState}([vend])
            for i in q:-1:1
                filter!(s->s[2] in good,steps[i])
                good=Set(s[1] for s in steps[i])
            end
            before=Dict{IState,Vector{Term}}()
            for i in 1:q
                after=Dict{IState,Vector{Term}}()
                for (u,v,g) in steps[i]
                    z=new_column!(m)
                    internal!(flux,z,q,0,u[2],u[3],g[1])
                    seedpair!(flux,z,q,0,u[2],u[3],u[4],g[1],seedlabel(g,u[2],q))
                    ginside!(flux,z,q,0,g,u[2])
                    ginside!(flux,z,q,0,g,mateport(v[2]))
                    push!(groups[g],Term(-1,z))
                    i>1 && push!(before[u],Term(-1,z))
                    i<q && push!(get!(after,v,Term[]),Term(1,z))
                    arc+=1
                end
                for ts in values(before)
                    emit_row!(m,ts)
                end
                before=after
            end
        end
    end
    for ts in values(groups)
        emit_row!(m,ts)
    end
    println("ordinary q=",q," germs=",length(groups)," arcs=",arc)
end
function tangent(g,j,cap,nmarks,next,ntotal)
    g[5+j] && return Int[]
    tip,cut=g[1+j],g[3+j]
    side=INCIDENT[g[1]][j]
    if nmarks>0
        isempty(cut) && tip==(next,1) && (side==1 || ntotal<3) && return [3side]
        return Int[]
    end
    !isempty(cut) && return cap[2]==1 && cap[1]==first_from(cut,side,g[1]) ? [3side-2] : Int[]
    tip==cap ? [3side-1] : Int[]
end

side_lengths(::RightGeometry) = ((1,0,0),(0,1,0),(0,0,1))
side_lengths(::IsoscelesGeometry) = ((1,0,0),(1,0,0),(0,0,1))
function sign_radical(a,c,n)
    a==0 && return sign(c)
    (c==0 || sign(a)==sign(c)) && return sign(a)
    sign(a)*sign(a*a-n*c*c)
end
function positive_length(g::IntervalGeometry,a,b,c)
    k=g.interval
    if k==1
        return sign_radical(a+b,c,2)>0 || sign_radical(a+c*2,b,3)>0 ||
            (c<0 && b>0 && 2b*b>c*c && 4b*b<3c*c && a>0 && a*a>c*c-b*b)
    elseif k==2
        return sign_radical(a+c*2,b,3)>0 || sign_radical(a+2b,c,5)>0 ||
            (c<0 && b>0 && 4b*b>3c*c && 5b*b<4c*c && a>0 && a*a>c*c-b*b)
    end
    b+c>0 && return true
    b+c==0 && (a>0 || (a==0 && c>0)) && return true
    sign_radical(a+2b,c,5)>0 && return true
    c<0 && b>0 && b < -c && 5b*b>4c*c && a>0 && a*a>c*c-b*b
end
function positive_length(::BoundaryGeometry,a,b,c)
    b+c>0 && return true
    b+c==0 && (a>0 || (a==0 && c>0)) && return true
    sign_radical(a+b,c,2)>0 && return true
    c<0 && b>0 && b < -c && 2b*b>c*c && a>0 && a*a>c*c-b*b
end
function rational_bounds(x,which,n=24)
    term=which==:cos ? one(x) : x
    partial=zero(x)
    for k in 0:(n-1)
        partial+=term
        term*= which==:cos ? -x*x/((2k+1)*(2k+2)) :
            which==:sin ? -x*x/((2k+2)*(2k+3)) :
            -x*x*(2k+1)/(2k+3)
    end
    minmax(partial,partial+term)
end
# Bound π by Machin's formula and enclose the normalized leg and hypotenuse lengths.
function fixed_geometry(num,den)
    mask=(0,den%2,(den-num)%2)
    isolated=only(filter(j->count(==(mask[j]),mask)==1,1:3))
    a,b=rational_bounds(big(1)//5,:atan)
    c,d=rational_bounds(big(1)//239,:atan)
    lo=(16a-4d)*num/(2den)
    hi=(16b-4c)*num/(2den)
    sl=rational_bounds(lo,:sin)[1]
    su=rational_bounds(hi,:sin)[2]
    cl=rational_bounds(hi,:cos)[1]
    cu=rational_bounds(lo,:cos)[2]
    lower=(LENGTH_DEN,floor(Int,LENGTH_DEN*cl/su),floor(Int,LENGTH_DEN/su))
    upper=(LENGTH_DEN,ceil(Int,LENGTH_DEN*cu/sl),ceil(Int,LENGTH_DEN/sl))
    return FixedGeometry(num,den,isolated,lower,upper)
end
function lengthbounds(g::FixedGeometry,a,b,c)
    l,u=g.lower,g.upper
    a*LENGTH_DEN + b*(b>0 ? l[2] : u[2]) + c*(c>0 ? l[3] : u[3]),
    a*LENGTH_DEN + b*(b>0 ? u[2] : l[2]) + c*(c>0 ? u[3] : l[3])
end
positive_length(g::FixedGeometry,a,b,c)=last(lengthbounds(g,a,b,c))>0
positive_length(::IsoscelesGeometry,a,b,c)=sign_radical(a+b,c,2)>0
zero_length(::RightGeometry,a,b,c)=(a,b,c)==(0,0,0)
zero_length(::BoundaryGeometry,a,b,c)=(a,b,c) in ((0,0,0),(-2,1,0),(-2,0,1))
function zero_length(g::FixedGeometry,a,b,c)
    lo,hi=lengthbounds(g,a,b,c)
    return lo<=0<=hi
end
enough_room(g,s,k,n)=positive_length(g,(side_lengths(g)[s].-side_lengths(g)[k].-(n,0,0))...)
function span(shape,md,nmarks)
    t=relation(md)
    u=side_lengths(shape)[tangent_type(md)]
    t==1 && return ((0,0,0),u,false)
    t==2 && return (u,u,true)
    (u.+(nmarks-1,0,0),(0,0,1),false)
end
function fits(shape,kind,l,r,nl,nr)
    l0,l1,lf=span(shape,l,nl)
    r0,r1,rf=span(shape,r,nr)
    f=side_lengths(shape)[kind]
    low=f.-l0.-r0
    high=l1.+r1.-f
    lf&&rf && return zero_length(shape,low...)
    positive_length(shape,low...) && positive_length(shape,high...)
end

# At a flat incidence, join q−1 triangle corners into a fan of angle π.
# The first and last tangent contacts share the marked edge of the flat tile.
function trueflow!(shape,m,ps,x,q,flux)
    angles=angle_units(shape)
    target=2angles[1]
    groups=germgroups(ps,x,q,1)
    flats=flatgroups(ps,x,q)
    neigh,inc,out=germports(shape,groups,false)
    root=(0,0,(0,0,0),0,0,0)
    leaf=(target,0,(0,0,0),0,0,0)
    n=q-1
    arc=0
    for f in sort!(collect(keys(flats)))
        kind,c1,c2,cs,idx=f
        nl,nr=idx-1,length(cs)-idx
        markl,markr=nl>0 ? cs[idx-1] : 0,nr>0 ? cs[idx+1] : 0
        prev=Set{TState}()
        init=TStep[]
        for (p,g,j) in out, md in tangent(g,j,c1,nl,markl,length(cs))
            w=(angles[g[1]],md,p,phasechange(shape,p) ? 1 : 0,g[1],seedlabel(g,mateport(p),q))
            push!(init,(root,w,g,md))
            push!(prev,w)
        end
        steps=[init]
        for i in 2:n-1
            here=TStep[]
            next=Set{TState}()
            for u in prev, (p,g) in get(neigh,u[3],Tuple{PPort,Germ}[])
                k=u[4]+phasechange(shape,p)
                (shape isa IntervalGeometry || k<=1) || continue
                a=u[1]+angles[g[1]]
                a+angles[3]*(n-i)<=target<=a+angles[1]*(n-i) || continue
                w=(a,u[2],p,k,g[1],seedlabel(g,mateport(p),q))
                push!(here,(u,w,g,0))
                push!(next,w)
            end
            push!(steps,here)
            prev=next
        end
        last=TStep[]
        for p in prev, (g,j) in get(inc,p[3],Tuple{Germ,Int}[])
            p[1]+angles[g[1]]==target || continue
            for md in tangent(g,j,c2,nr,markr,length(cs))
                fits(shape,kind,p[2],md,nl,nr) || continue
                push!(last,(p,leaf,g,md))
            end
        end
        push!(steps,last)
        good=Set{TState}([leaf])
        for i in n:-1:1
            filter!(s->s[2] in good,steps[i])
            good=Set(s[1] for s in steps[i])
        end
        before=Dict{TState,Vector{Term}}()
        for i in 1:n
            after=Dict{TState,Vector{Term}}()
            for (u,v,g,md) in steps[i]
                z=new_column!(m)
                push!(groups[g],Term(-1,z))
                if i==1
                    push!(flats[f],Term(-1,z))
                    external!(flux,z,q,f,md,g[1],1)
                    goutside!(flux,z,q,f,md,g,1)
                else
                    push!(before[u],Term(-1,z))
                    internal!(flux,z,q,1,u[3],u[5],g[1])
                    seedpair!(flux,z,q,1,u[3],u[5],u[6],g[1],seedlabel(g,u[3],q))
                    ginside!(flux,z,q,1,g,u[3])
                end
                if i==n
                    external!(flux,z,q,f,md,g[1],2)
                    goutside!(flux,z,q,f,md,g,2)
                else
                    ginside!(flux,z,q,1,g,mateport(v[3]))
                end
                i<n && push!(get!(after,v,Term[]),Term(1,z))
                arc+=1
            end
            for ts in values(before)
                emit_row!(m,ts)
            end
            before=after
        end
    end
    for ts in Iterators.flatten((values(groups),values(flats)))
        emit_row!(m,ts)
    end
    println("true q=",q," germs=",length(groups)," flats=",length(flats)," arcs=",arc)
end

function generate_matrix(key::AbstractString, rawpath::AbstractString)
    shape=geometry_for(key)
    stars=make_stars(shape)
    ps,sites=make_profiles(shape,stars)
    open(rawpath,"w") do io
        matrix=MatrixWriter(io,0,0)
        x=[new_column!(matrix) for _ in eachindex(ps)]
        y=[new_column!(matrix) for _ in eachindex(stars)]
        # The upper bound on total tile mass is stored separately; x are its columns.
        actual(p,d)=sum(c->count(==(d),c),p.cuts)
        for (qv,t,r) in sites
            counts=[r==4 ? actual(p,qv) : Int(p.tips[r]==(qv,t)) for p in ps]
            emit_incidence!(matrix,vcat(counts,[-count(==((qv,t,r)),s) for s in stars]),vcat(x,y))
        end
        for (side,j,k) in ((1,1,2),(2,1,3),(3,2,3))
            bond!(matrix,ps,x,stars,side,j,k)
        end
        flux=Dict{Tuple,Vector{Term}}()
        for q in 4:(shape isa FixedGeometry ? 10 : 8)
            ordflow!(shape,matrix,ps,x,q,flux)
        end
        for q in 3:(shape isa FixedGeometry ? 8 : 5)
            trueflow!(shape,matrix,ps,x,q,flux)
        end
        for terms in values(flux)
            emit_row!(matrix,terms)
        end
        return (rows=matrix.rows,columns=matrix.columns,profiles=length(ps))
    end
end

# The caller picks an accumulator type that bounds every partial sum. Hash the
# same bytes that supply the coefficients; consecutive records may contribute
# more than once to the same matrix entry.
function right_column_bound(::Type{T}, matrixfile, rows, columns, profiles,
                            row_weights, scale, byte_count) where {T<:Integer}
    weights = T.(row_weights)
    scores = zeros(T, columns)
    fill!(view(scores, 1:profiles), T(scale))
    digest = SHA.SHA2_256_CTX()
    bytes = Vector{UInt8}(undef, 12 * 65536)
    words = reinterpret(Int32, bytes)
    open(matrixfile, "r") do stream
        remaining = byte_count
        while remaining > 0
            count = min(remaining, length(bytes))
            readbytes!(stream, bytes, count) == count ||
                error("truncated coefficient matrix: $matrixfile")
            SHA.update!(digest, bytes, count)
            for pos in 1:3:div(count, 4)
                row = Int(ltoh(words[pos]))
                col = Int(ltoh(words[pos + 1]))
                value = ltoh(words[pos + 2])
                1 <= row <= rows && 1 <= col <= columns ||
                    error("coefficient index ($row, $col) outside $rows by $columns: $matrixfile")
                scores[col] += value * weights[row]
            end
            remaining -= count
        end
        eof(stream) || error("coefficient matrix changed size during verification: $matrixfile")
    end
    return maximum(scores), bytes2hex(SHA.digest!(digest))
end

function verify_model(key::AbstractString, matrixfile::AbstractString, counts, data::AbstractString)
    directory = joinpath(data, "other_right")
    expected = read_json(joinpath(directory, "$key.json"))
    field = read_json(joinpath(directory, "$key.w.json.gz"))
    isintegerfield(x) = x isa Integer && !(x isa Bool)
    names = ("rows", "columns", "profiles", "D", "maximum", "margin")
    Set(keys(expected)) == Set(("key", "sha256", names...)) &&
        expected["key"] == key && all(name -> isintegerfield(expected[name]), names) ||
        error("$key: invalid certificate metadata")

    dims = (counts.rows, counts.columns, counts.profiles)
    all(isintegerfield, dims) && all(x -> 0 < x <= typemax(Int32), dims) &&
        dims[3] <= dims[2] || error("$key: invalid matrix dimensions $dims")
    dims == (expected["rows"], expected["columns"], expected["profiles"]) ||
        error("$key: matrix dimensions differ from the certificate: $dims")
    rows, columns, profiles = Int.(dims)
    weights = field["weights"]
    scale = field["scale"]
    weights isa AbstractVector && length(weights) == rows && all(isintegerfield, weights) ||
        error("$key: expected $rows integer row weights")
    isintegerfield(scale) && scale > 0 && scale == expected["D"] ||
        error("$key: invalid integer scale or mismatch with certificate")

    byte_count = filesize(matrixfile)
    records, remainder = divrem(byte_count, 12)
    iszero(remainder) || error("$key: matrix length $byte_count is not a multiple of 12")
    # |Int32 coefficient| <= 2^31. No partial column sum can exceed the
    # scale plus this bound times the largest weight and the record count.
    largest_weight = maximum(x -> abs(big(x)), weights)
    score_bound = big(scale) + big(records) * (big(1) << 31) * largest_weight
    accumulator = max(largest_weight, score_bound) <= typemax(Int128) ? Int128 : BigInt
    h, checksum = right_column_bound(accumulator, matrixfile, rows, columns, profiles,
                                     weights, scale, byte_count)
    margin = big(scale) - 7 * big(h)
    checksum == expected["sha256"] || error("$key: matrix SHA-256 mismatch: $checksum")
    h == expected["maximum"] || error("$key: maximum column score $h differs from the certificate")
    margin == expected["margin"] && margin > 0 ||
        error("$key: invalid or mismatched strict margin D-7H=$margin")

    println("$key: rows=$rows columns=$columns profiles=$profiles D=$scale H=$h D-7H=$margin sha256=$checksum")
    return (; key, rows, columns, profiles, D=scale, maximum=h, margin, sha256=checksum)
end

# Reconstruct the original negative-mass LP. The matrix stores its homogeneous
# equality rows; nonnegativity, the tile-mass cap, and the objective are implicit.
function right_dual_rows(rawpath, nrows, ncolumns)
    entries = [Tuple{Int32,Int32}[] for _ in 1:nrows]
    bytes = filesize(rawpath)
    rem(bytes, 12) == 0 || error("truncated coefficient matrix: $rawpath")
    buffer = Vector{UInt8}(undef, 12 * 65536)
    words = reinterpret(Int32, buffer)
    open(rawpath, "r") do io
        remaining = bytes
        while remaining > 0
            count = min(remaining, length(buffer))
            readbytes!(io, buffer, count) == count || error("truncated matrix: $rawpath")
            for i in 1:3:div(count, 4)
                row = ltoh(words[i])
                col = ltoh(words[i+1])
                coefficient = ltoh(words[i+2])
                1 <= row <= nrows && 1 <= col <= ncolumns ||
                    error("invalid coefficient index ($row, $col) in $rawpath")
                push!(entries[row], (col, coefficient))
            end
            remaining -= count
        end
        eof(io) || error("matrix size changed during search: $rawpath")
    end
    return entries
end

function right_affine_terms(::Type{Term}, entries, variables) where {Term}
    return Term[Term(Float64(coefficient), variables[col]) for (col, coefficient) in entries]
end

# For any normalized tiling the mass cap has right-hand side 1; the
# homogeneous equality rows have right-hand side 0. Each variable lies in
# [0,3], so a negative residual r costs at most -3r in the exact lower bound.
function right_exact_dual(entries, columns, profiles, mass_weight, row_weights, den)
    mass_weight <= 0 || error("the dual of the tile-mass upper bound must be nonpositive")
    residual = zeros(BigInt, columns)
    fill!(view(residual, 1:profiles), -den - mass_weight)
    for (row, weight) in zip(entries, row_weights)
        iszero(weight) && continue
        for (col, coefficient) in row
            residual[col] -= weight * coefficient
        end
    end
    loss = 3 * sum(r -> max(zero(r), -r), residual)
    numerator = mass_weight - loss
    numerator > -den || error("integer lower bound $(numerator//den) does not exclude unit mass")
    return numerator // den, loss
end

function right_search_with_solver(backend, modelkey, rawpath, counts)
    dims = (counts.rows, counts.columns, counts.profiles)
    all(x -> x isa Integer && !(x isa Bool) && 0 < x <= typemax(Int32), dims) &&
        dims[3] <= dims[2] || error("$modelkey: invalid dimensions $dims")
    rows, columns, profiles = Int.(dims)
    entries = right_dual_rows(rawpath, rows, columns)
    moi = backend.MOI
    model = backend.Optimizer()
    moi.set(model, moi.Silent(), true)
    for (name, value) in (("threads", 1), ("solver", "ipm"), ("run_crossover", "off"),
                          ("time_limit", modelkey in ("l2", "iso") ? 110.0 : 55.0))
        moi.set(model, moi.RawOptimizerAttribute(name), value)
    end
    variables = moi.add_variables(model, columns)
    moi.add_constraints(model, variables, fill(moi.GreaterThan(0.0), columns))
    term = moi.ScalarAffineTerm{Float64}
    affine = moi.ScalarAffineFunction{Float64}
    mass = affine([term(1.0, variables[j]) for j in 1:profiles], 0.0)
    cap = moi.add_constraint(model, mass, moi.LessThan(1.0))
    equalities = [moi.add_constraint(model, affine(right_affine_terms(term, row, variables), 0.0),
                                     moi.EqualTo(0.0)) for row in entries]
    objective = affine([term(-1.0, variables[j]) for j in 1:profiles], 0.0)
    moi.set(model, moi.ObjectiveSense(), moi.MIN_SENSE)
    moi.set(model, moi.ObjectiveFunction{affine}(), objective)
    moi.optimize!(model)
    status = moi.get(model, moi.TerminationStatus())
    status == moi.OPTIMAL || error("$modelkey: solver did not return an optimal dual (status=$status)")
    den = big(10)^10
    function rounded_weight(constraint)
        value = moi.get(model, moi.ConstraintDual(), constraint)
        isfinite(value) || error("$modelkey: nonfinite dual multiplier")
        return round(BigInt, value * Float64(den))
    end
    mass_weight = rounded_weight(cap)
    row_weights = rounded_weight.(equalities)
    bound, loss = right_exact_dual(entries, columns, profiles, mass_weight, row_weights, den)
    used = !iszero(mass_weight) + count(!iszero, row_weights)
    println("$modelkey: status=$status denominator=$den nonzero_duals=$used ",
            "mass_dual=$mass_weight residual_loss=$loss exact_lower_bound=$bound > -1")
    return (; key=modelkey, denominator=den, mass_weight, row_weights, loss, lower_bound=bound)
end

"""Search with HiGHS.jl and verify the resulting rational lower bound using integers.
An already loaded HiGHS-compatible module may be passed as the optimizer keyword."""
function search_dual(modelkey::AbstractString, rawpath::AbstractString, counts; optimizer=nothing)
    if isnothing(optimizer)
        isnothing(Base.find_package("HiGHS")) &&
            error("Install HiGHS.jl in the active Julia environment to search for a new dual")
        optimizer = Base.require(@__MODULE__, :HiGHS)
    end
    return Base.invokelatest(right_search_with_solver, optimizer, modelkey, rawpath, counts)
end

function run_model(key::AbstractString; data=data_root())
    mktempdir(scratch_parent()) do dir
        path=joinpath(dir,"matrix.raw")
        counts=generate_matrix(key,path)
        return verify_model(key,path,counts,data)
    end
end

function run_all(; data=data_root())
    return [run_model(key;data=data) for key in MODEL_KEYS]
end

function search_model(key::AbstractString; optimizer=nothing)
    if isnothing(optimizer)
        isnothing(Base.find_package("HiGHS")) &&
            error("Install HiGHS.jl in the active Julia environment to search for a new dual")
        optimizer = Base.require(@__MODULE__, :HiGHS)
    end
    mktempdir(scratch_parent()) do dir
        path=joinpath(dir,"matrix.raw")
        counts=generate_matrix(key,path)
        return search_dual(key,path,counts;optimizer)
    end
end

end # module RightBranches

function triangle_branches_help(io=stdout)
    println(io, """
    Usage: julia --startup-file=no --threads=1 triangle_branches.jl COMMAND [CASE]

      all                 Rebuild and verify all thirteen nonright and ten right branches.
      nonright [ID]       Rebuild the nonright matrices, compare their bytes with the
                          appendix, and verify their integer bounds; optionally select
                          one numeric coarse ID from nonright/cases.tsv.
      verify-nonright     Check all archived nonright integer certificates directly.
      right [KEY]         Rebuild and verify the right models, or select one of
                          i1, i2, i3, l2, e36, e38, iso, e18, e15, e25.
      search-nonright ID  Use optional HiGHS.jl to search for a fresh dual on the
                          selected nonright model, then check it by integer arithmetic.
      search-right KEY    Use optional HiGHS.jl to search for new weights for one
                          right-triangle model and check its integer score bound.
      --help              Show this help.

    Install the electronic appendix using appendix.jl install before replay.
    The default data directory is data/ beside this program. TILING_DATA overrides it.""")
end

function triangle_branches_main(args=ARGS)
    if isempty(args) || first(args) in ("--help","-h","help")
        triangle_branches_help()
        return
    end
    command = first(args)
    if command == "all" && length(args) == 1
        NonrightBranches.rebuild_archives(joinpath(AppendixData.data_root(),"nonright"))
        RightBranches.run_all()
    elseif command == "nonright" && length(args) in 1:2
        id = length(args) == 2 ? parse(Int,args[2]) : nothing
        NonrightBranches.rebuild_archives(joinpath(AppendixData.data_root(),"nonright"); selected=id)
    elseif command == "verify-nonright" && length(args) == 1
        NonrightBranches.verify_archives(joinpath(AppendixData.data_root(),"nonright"))
    elseif command == "right" && length(args) in 1:2
        length(args) == 1 ? RightBranches.run_all() : RightBranches.run_model(args[2])
    elseif command == "search-nonright" && length(args) == 2
        NonrightBranches.search_model(parse(Int,args[2]))
    elseif command == "search-right" && length(args) == 2
        RightBranches.search_model(args[2])
    else
        throw(ArgumentError("Unknown command or incorrect arguments; see triangle_branches.jl --help"))
    end
end

if abspath(PROGRAM_FILE) == @__FILE__
    triangle_branches_main()
end
