#!/usr/bin/env julia
# Exact finite reductions for convex monohedral tilings. Run with Julia 1.11.5.
module Reductions

include(joinpath(@__DIR__, "appendix.jl"))

module AngleSpectra
# Keep rational angular parameters and primitive integer angle ratios exact.

const Q = Rational{Int}
struct Fan{M}
    counts::NTuple{M,Int}
    eps::Int
end
degree(f::Fan) = sum(f.counts) + f.eps

# Ordered weak compositions: angle slots are not merged when equal.
function words(m, n)
    n >= 0 || return Tuple[]
    m == 1 && return [(n,)]
    return [(i, rest...) for i in 0:n for rest in words(m-1, n-i)]
end
dotproduct(a,b) = sum(a .* b)
function fans(a::NTuple{M,<:Rational}, maxfull, maxhalf) where {M}
    [Fan{M}(c,e) for e in 0:1 for q in 3:(e==0 ? maxfull : maxhalf)
        for c in words(M,q-e) if dotproduct(a,c)==180(2-e)]
end
arity(f::Fan{M}) where {M} = M
function includes(f::Fan, a, b)
    f.counts[a] >= 1 + Int(a==b) && f.counts[b] >= 1
end
rationaltuple(a) = Tuple(Q.(a))
spect(a) = Tuple(sort(collect(a)))
function ratio(a)
    l = foldl(lcm, map(denominator, a))
    p = Tuple(Int(u*l) for u in a)
    d = foldl(gcd,p)
    return Tuple(div(u,d) for u in p)
end
function anglefromratio(a)
    Tuple(360u//sum(a) for u in a)
end

const FAMILIES4 = (
    ((0,1,1,1),(3,-1,2,-4),1//4),
    ((0,1,1,1),(1,-2,0,1),1//2),
    ((0,1,1,1),(1,-1,0,0),1//2),
)
allowed4(i,x) = i==1 ? x>=1//31 : i==2 ? x>=1//11 : x in (1//7,2//9,3//11,1//4,1//2)
const QUAD_PARAMETERS = (
    ([1//28,1//22,1//16,1//12,3//16,7//34,3//14], [1//20,17//80,5//22,17//74]),
    ([1//10,1//8,1//6,1//4,3//8,7//18,9//22,5//12,7//16,9//20], [3//20,17//40,15//34,13//28,17//36]),
    ([1//4], Q[]),
)
function quadrilateral_parameters()
    spectra = Set{NTuple{4,Int}}()
    for (i,(a,b,top)) in enumerate(FAMILIES4)
        full,half = Set{Q}(),Set{Q}()
        for (m,h) in ((12,3//1),(11,3//1),(10,3//2)), c in words(4,m)
            intercept,slope = dotproduct(a,c),dotproduct(b,c)
            if slope==0
                @assert intercept != h
                continue
            end
            x = (h-intercept)/slope
            (i==3 ? 0 < x <= top : 0 < x < top) || continue
            (allowed4(i,x) && iseven(denominator(x))) || continue
            push!(h==3 ? full : half, x)
            push!(spectra, ratio(spect(a .+ x .* b)))
        end
        @assert full==Set(QUAD_PARAMETERS[i][1]) && half==Set(QUAD_PARAMETERS[i][2])
    end
    @assert length(spectra)==27
    return spectra
end

# Degree budgets: angles that cannot occur at q=3 raise the per-tile budget.
const RESIDUES = [
    ((2,13,28,41),2,[1,3,7,10]), ((2,15,17,32),2,[1,3,5]),
    ((2,9,20,29),2,[2,3,4,6]), ((2,9,11,20),2,[2,4,6]),
    ((2,5,12,17),2,[1,2]), ((1,4,6,7),1,[1,2]),
    ((4,9,22,31),2,[2,4]), ((4,7,18,25),2,[1]), ((4,9,13,22),2,[4]),
]
const HALF_FANS = [
    ((2,17,36,53),2,[10,12,27]), ((2,17,19,36),2,[10,11]),
    ((4,15,34,49),2,[10]), ((6,17,40,57),2,[10]),
    ((4,17,21,38),2,[10]), ((3,14,20,23),1,[10]), ((3,16,19,22),1,[10]),
]
function residue_checks()
    for (a,k,expected) in RESIDUES
        f=fans(anglefromratio(a),12,11)
        @assert !any(g->degree(g)==3 && g.counts[k]>0, f)
        @assert anglefromratio(a)[k] != 30
        B,C,D = (a[j]-a[1] for j in 2:4)
        H=sum(a)-11a[1]
        residues=sort(unique([mod(H-C*c-D*d,B) for c in 0:fld(H,C) for d in 0:fld(H-C*c,D)]))
        @assert residues == expected
        @assert !any(g->degree(g)==11 && g.eps==0,f)
    end
end
function half_fan_checks()
    for (a,k,expected) in HALF_FANS
        f=fans(anglefromratio(a),12,11)
        @assert !any(g->degree(g)==3 && g.counts[k]>0, f)
        H=sum(a)//2
        actual=sort(unique([sum(c) for j in 1:fld(H,minimum(a))
            for c in words(4,j) if dotproduct(a,c)==H]))
        @assert actual == expected && minimum(actual)>=10
    end
end

# Conservative radial and rim tests for the degree-eleven chain.
# A length tag is only a necessary equal-length test. At a far half-vertex
# we permit overrun without proving metric feasibility. This *enlarges* the
# candidate list, which suffices to certify an upper bound for chain length.
const CHAINS = [
   ((1,8,10,11),(2,3,3)), ((1,8,9,10),(2,4,4)),
   ((2,7,16,23),(1,2,2)), ((1,6,7,8),(2,4,4)),
   ((2,7,9,16),(1,1,2)), ((2,3,8,11),(1,2,2)),
]
side(u,v) = minmax(u,v)
function maxchain(allfans, order, tags)
    a, p, mid, r = order
    @assert a==1
    states = [
        ((o[1],ds[1]),(o[2],ds[2]),(o[3],ds[3]))
        for o in ((p,mid,r),(r,mid,p)) for ds in ((4,3,3),(3,4,3),(3,3,4))
        if all(any(f->degree(f)==d && f.counts[v]>0,allfans) for (v,d) in zip(o,ds))
    ]
    function exterior(midv, midd, rimcorner, third, exteriorcorner)
        same_length = tags[side(rimcorner,midv)]==tags[side(third,exteriorcorner)]
        any(f -> degree(f)==midd && ((same_length && includes(f,midv,exteriorcorner)) ||
                                   (f.eps==1 && f.counts[midv]>0)), allfans)
    end
    function compatible(s,t)
        p,qd=s[3]
        r,qr=t[1]
        qd==qr && tags[side(a,p)]==tags[side(a,r)] || return false
        for f in allfans
            degree(f)==qd && includes(f,p,r) || continue
            qd==4 && return true
            @assert qd==3 && f.eps==0
            x=only([j for j in 1:4 for _ in 1:(f.counts[j]-Int(j==p)-Int(j==r))])
            ix=findfirst(==(x),order)
            L,R=order[mod1(ix-1,4)],order[mod1(ix+1,4)]
            if (exterior(s[2]...,p,x,L) && exterior(t[2]...,r,x,R)) ||
               (exterior(s[2]...,p,x,R) && exterior(t[2]...,r,x,L))
               return true
            end
        end
        return false
    end
    chain = states
    for k in 1:5
        isempty(chain) && return k-1
        chain=[t for t in states if any(s->compatible(s,t), chain)]
    end
    return 5
end
function chain_checks()
    for (a,expected) in CHAINS
        angle=anglefromratio(a)
        @assert angle[1] < (180-angle[2])/2
        f=fans(angle,12,11)
        @assert !any(g->degree(g) in (3,11) && g.eps==1,f)
        @assert all(g->degree(g)!=11 || g.counts[1]==9, f)
        # A 12-star's 3-degree outer corners exclude any source role unless
        # all three of its other roles can occur at degree three.
        possible = [any(g->degree(g)==3 && g.counts[j]>0,f) for j in 1:4]
        @assert all(g->degree(g)!=12 ||
            any(j->g.counts[j]>0 && any(k->j!=k && !possible[k],1:4),1:4), f)
        actual = Int[]
        for (i,o) in enumerate(((1,2,3,4),(1,2,4,3),(1,3,2,4)))
            maps = [Dict(side(o[j],o[mod1(j+1,4)])=>tag[j] for j in 1:4)
                for tag in (i==1 ? [(0,1,s,t) for s in 0:1 for t in 0:1] : [(0,0,0,0)])]
            push!(actual,maximum(maxchain(f,o,map) for map in maps))
        end
        @assert Tuple(actual)==expected (a,actual,expected)
    end
end

const TRI = (
  (0,90,90),(0,60,120),(0,90,90),(0,60,120),
)
const SLOPE = (
  (1//1,-1//1,0//1),(1//1,-2//3,-1//3),
  (1//1,-3//2,1//2),(1//1,-1//1,0//1),
)
negE(i,c,h) = i==1 ? c[1]<c[2] : i==3 ? c[2]+c[3]>2h : c[2]+2c[3]>3h
const TRI_PARAMETERS = (
    [18,45//2,30,36,270//7,45],
    [90//7,180//11,45//2,360//13,30,36],
    [12,180//13,180//11,20,45//2,180//7,540//19,30,540//17,360//11,100//3,36],
    [60//7,10,12,15,120//7,20,45//2,24,180//7,80//3,300//11,30],
)
xangle(i,x) = rationaltuple(TRI[i] .+ x .* SLOPE[i])
function negparameters(i,limit; closed)
    # If S(0)>180h and the solution x is at most limit, necessarily
    # S(limit)<=180h. Its least coefficient bounds the sum of counts.
    a,b=TRI[i],SLOPE[i]
    endpoints=a .+ limit .* b
    xs = Set{Q}()
    for h in 1:2, m in 0:fld(180h,minimum(endpoints)), c in words(3,m)
        u,s=dotproduct(a,c),dotproduct(b,c)
        (negE(i,c,h) && u>180h && dotproduct(endpoints,c)<=180h) || continue
        @assert s<0
        x=(180h-u)/s
        (closed ? 0<x<=limit : 0<x<limit) && push!(xs,x)
    end
    xs
end
function triangletables()
    open_parameters=ntuple(i->sort(collect(negparameters(i,30;closed=false))),4)
    @assert map(length,open_parameters)==(2,4,7,11)
    closed_parameters=ntuple(i->sort(collect(negparameters(i,(45,36,36,30)[i];closed=true))),4)
    @assert closed_parameters==TRI_PARAMETERS
    distinct=Set(xangle(i,t) for i in 1:4 for t in closed_parameters[i])
    @assert length(distinct)==35 && xangle(2,36)==xangle(3,36)
    return open_parameters,closed_parameters
end

# N=15: six sums and degree-parity conditions.
const TABLE2 = (
    (2,90//7), (3,45//2), (3,540//17), (2,360//13), (3,360//11), (2,30)
)
function fifteen_parities()
    for (i,x) in TABLE2
        ff=fans(xangle(i,x),13,11)
        @assert !any(f->degree(f)==5,ff)
        @assert !any(f->degree(f)==13 && all(isodd,f.counts),ff)
    end
end

# N=13 odd-degree fans. Listed before propagation eliminates 11 and 8.
const ODD_FANS = [
  (3,360//11,[[],[(1,8,0,0)],[(11,0,0,0)]]),
  (3,45//2,[[(1,6,0,0)],[(7,0,2,0),(8,0,0,1)],[(9,1,1,0)]]),
  (3,540//17,[[(0,6,1,0)],[(2,7,0,0),(8,0,1,0)],[(10,1,0,0)]]),
  (2,30,[[(6,0,0,1)],[(0,9,0,0),(7,1,1,0)],[(8,3,0,0)]]),
]
const NEGATIVE_FANS = [
    (45//2,[(1,9,0,0)]), (80//3,[(1,10,0,0)]), (300//11,[(0,11,0,0)]),
    (10,[(1,7,0,0)]), (180//7,[(0,7,1,0),(2,9,0,0)]),
]
function exceptional_fans()
    for (i,x,expected) in ODD_FANS
        ff=fans(xangle(i,x),11,9)
        @assert !any(f->degree(f) in (3,5), ff)
        @assert [sort([(f.counts...,f.eps) for f in ff if degree(f)==q]) for q in (7,9,11)]==expected
    end
    for (x,expected) in NEGATIVE_FANS
        ff=fans(xangle(4,x),12,10)
        @assert sort([(f.counts...,f.eps) for f in ff if negE(4,f.counts,2-f.eps)])==expected
    end
end

function curvature(q)
    1-length(q)//2+sum(1//d for d in q)
end
# Each cut list here just allocates q>=3 to all boundary points; it does
# not assert such a configuration is geometrically realizable.
function degreepartitions(n,t,low=3)
    n==0 && return t==0 ? [()] : Tuple[]
    [(q, rest...) for q in low:fld(t,n) for rest in degreepartitions(n-1,t-q,q)]
end
function budget13()
    no_cut=[p for p in degreepartitions(4,21) if curvature(p)>=0]
    @assert no_cut==[(3,3,3,12),(3,3,4,11)]
    @assert maximum(curvature(p) for p in degreepartitions(4,21) if p ∉ no_cut)==-1//30
    @assert maximum(curvature(p) for m in 5:13 for p in degreepartitions(m,13+2m))==-5//66
    @assert maximum(curvature(p) for p in degreepartitions(5,23) if maximum(p)<=10)==-3//20
    @assert (7//8)*(1//132)-(1//8)*(5//66)==-1//352
    p,q,r=(curvature((9,4,6))-1//48,curvature((9,4,4,4))+1//48,
           curvature((4,4,4,9))-3//48)
    @assert (p,q,r)==(1//144,-17//144,-29//144)
    @assert (8p+q,8p+r)==(-1//16,-21//144)
    @assert curvature((6,6,7))==-1//42 && curvature((6,8,5))==-1//120
end

function main()
    println("Independent exact arithmetic audit (Julia ", VERSION, ").")
    spectra=quadrilateral_parameters()
    residue_checks(); half_fan_checks(); chain_checks()
    @assert all(x->x in spectra,first.(RESIDUES)) &&
            all(x->x in spectra,first.(HALF_FANS)) &&
            all(x->x in spectra,first.(CHAINS))
    left=setdiff(spectra,first.(RESIDUES),first.(HALF_FANS),first.(CHAINS))
    @assert left==Set(ratio(Q.(a)) for a in [(15,90,120,135),(45//2,90,225//2,135),(30,60,120,150),
       (30,90,120,120),(30,80,110,140)])
    println("N=13 quadrilateral spectra: ",length(spectra))
    println("Degree residues: 9; half-vertex budgets: 7; chain checks: 6; other spectra: 5.")
    opened, closed=triangletables()
    println("Open-interval triangle family counts: ",map(length,opened))
    println("Closed-interval triangle family counts: ",map(length,closed),"; distinct: 35.")
    fifteen_parities()
    exceptional_fans()
    budget13()
    println("N=15 six parity tests; N=13 exceptional fans and degree/curvature tests passed.")
end

end # module AngleSpectra

module QuadrilateralThirteen

# Each integer spectrum is the primitive ratio of its four angles.
function compositions(m, n)
    m == 1 && return [(n,)]
    [(j, tail...) for j in 0:n for tail in compositions(m-1, n-j)]
end

function spectra()
    result = Set{NTuple{4,Int}}()
    for (b, top, closed) in [((3,-1,2,-4),1//4,false),
                              ((1,-2,0,1),1//2,false),
                              ((1,-1,0,0),1//2,true)]
        for (m,h) in ((12,3//1),(11,3//1),(10,3//2)), c in compositions(4,m)
            intercept = m-c[1]
            slope = sum(c .* b)
            if slope == 0
                @assert intercept != h
                continue
            end
            x = (h-intercept)/slope
            0 < x && (closed ? x <= top : x < top) || continue
            a = (0,1,1,1) .+ x .* b
            u = sort!([Int(y*denominator(x)) for y in a])
            push!(result, Tuple(u .÷ gcd(u...)))
        end
    end
    result
end

function survives(u, words)
    scale = sum(u)
    stars = [(q,e,c) for (q,e,c) in words if 2sum(u .* c)==(2-e)*scale]
    while !isempty(stars)
        any(s -> s[2]==1, stars) || return false
        any(s -> s[1]>=11, stars) || return false
        minima = ntuple(i -> minimum((q-2 for (q,e,c) in stars if c[i]>0); init=14),4)
        before = length(stars)
        # Budget for the tile contributing each indicated corner and for the flat tile.
        filter!(stars) do (q,e,c)
            (e==0 || q-2+sum(minima)<=13) &&
            all(i -> c[i]==0 || q-2+sum(minima)-minima[i]<=13, 1:4)
        end
        length(stars)==before && return true
    end
    false
end

function check_spectra()
    words=[(q,e,c) for e in 0:1 for q in 3:(12-e) for c in compositions(4,q-e)]
    candidates=spectra()
    kept=sort!([u for u in candidates if survives(u,words)])
    expected = [(1,2,4,5), (1,3,4,4), (1,4,5,6), (1,6,7,8),
                (1,6,8,9), (1,8,9,10), (1,8,10,11), (2,3,8,11),
                (2,7,9,16), (2,7,16,23), (3,8,11,14)]
    @assert length(candidates) == 84
    @assert kept == expected
    println("Initial distinct spectra = ",length(candidates))
    println("Remaining distinct spectra = ",length(kept))
    foreach(println,kept)
end

# Independent ordered-side check of the six chain bounds in Table 4.
const SIDE_ORDERS = ((1,2,3,4), (1,2,4,3), (1,3,2,4))
const CHAIN_BOUNDS = [
    (1,8,10,11) => [2,3,3], (1,8,9,10) => [2,4,4],
    (2,7,16,23) => [1,2,2], (1,6,7,8) => [2,4,4],
    (2,7,9,16) => [1,1,2], (2,3,8,11) => [1,2,2],
]

function side_index(a, b)
    mod1(b+1,4) == a && return b
    @assert mod1(a+1,4) == b
    return a
end

function vertex_pairs(weights)
    full_turn = sum(weights)
    @assert iseven(full_turn)
    angles = (weights..., full_turn ÷ 2)
    pairs = Set{NTuple{3,Int}}()
    for q in (3,4), counts in compositions(5,q)
        counts[5] <= 1 && sum(counts .* angles) == full_turn || continue
        for a in 1:5, b in 1:5
            if counts[a] >= 1 + Int(a==b) && counts[b] >= 1
                push!(pairs, (q,a,b))
            end
        end
    end
    return pairs
end

function chain_states(pairs)
    states = NTuple{6,Int}[]
    for roles in ((2,3,4),(4,3,2)), degrees in ((3,3,4),(3,4,3),(4,3,3))
        if all(any((q,x,y) in pairs for y in 1:5) for (q,x) in zip(degrees,roles))
            push!(states, (roles...,degrees...))
        end
    end
    return states
end

function chain_join(left, right, weights, lengths, pairs)
    _, lb, lc, _, lqb, lqc = left
    ra, rb, _, rqa, rqb, _ = right
    lqc == rqa && (lqc,lc,ra) in pairs || return false
    lengths[side_index(lc,1)] == lengths[side_index(ra,1)] || return false
    lqc == 4 && return true

    # At a degree-3 join a single outside tile fills the remaining angle.
    # Follow both of its incident sides to the adjacent corners of the chain.
    for u in 1:4
        weights[u] + weights[lc] + weights[ra] == sum(weights) || continue
        for direction in (-1,1)
            rim = ((mod1(u+direction,4),lc,lb,lqb),
                   (mod1(u-direction,4),ra,rb,rqb))
            compatible = all(rim) do (neighbor, a, b, q)
                outer = lengths[side_index(u,neighbor)]
                inner = lengths[side_index(a,b)]
                outer >= inner && (q,b,outer == inner ? neighbor : 5) in pairs
            end
            compatible && return true
        end
    end
    return false
end

function chain_bound(spectrum, order)
    weights = ntuple(i -> spectrum[order[i]],4)
    pairs = vertex_pairs(weights)
    states = chain_states(pairs)
    longest = 0
    for lengths in Iterators.product(ntuple(_ -> 1:4,4)...)
        # Every weak ordering of the four side lengths occurs exactly once.
        length(unique(lengths)) == maximum(lengths) || continue
        order == first(SIDE_ORDERS) && lengths[1] == lengths[2] && continue
        adjacent = [[j for j in eachindex(states)
                       if chain_join(left,states[j],weights,lengths,pairs)] for left in states]
        frontier = Set(eachindex(states))
        for k in 1:7
            isempty(frontier) && break
            longest = max(longest,k)
            frontier = Set(j for i in frontier for j in adjacent[i])
        end
    end
    return longest
end

function check_chain_bounds()
    for (spectrum, expected) in CHAIN_BOUNDS
        bounds = [chain_bound(spectrum, order) for order in SIDE_ORDERS]
        @assert bounds == expected (spectrum,bounds)
        println(spectrum, " ", bounds)
    end
end

end # module QuadrilateralThirteen

module QuadrilateralEleven
using ..AppendixData: read_json, data_root

# Here angles are exact rational numbers of degrees.

const AngleSpec = NTuple{4,Rational{Int}}
const Fan = Tuple{Int,Bool,NTuple{4,Int}}

parts(n) = [(a,b,c,n-a-b-c) for a in 0:n for b in 0:n-a for c in 0:n-a-b]
dot4(x,y) = sum(x[i]*y[i] for i in 1:4)
ordered(α) = Tuple(sort(collect(α)))

function fan_types(α)::Vector{Fan}
    f = Fan[]
    for (half,ns,target) in ((false,3:10,360),(true,2:8,180)), n in ns, u in parts(n)
        if dot4(α,u)==target
            push!(f,(n+Int(half),half,u))
        end
    end
    return f
end

function has_witnesses(f; require9, single)
    half = any(t -> t[2], f)
    degree9 = any(t -> t[1]==9, f)
    degree10 = any(t -> t[1]==10, f)
    return half && (!require9 || degree9) &&
           (single ? degree10 : (degree9 || degree10))
end

# Necessary local tile-budget consistency. The word of cuts is relaxed to a
# multiset. The extra DP records the possible sum of all chosen cut weights.
function tile_budget_prune(α)
    f=fan_types(α)
    while true
        weights=[unique([q-2 for (q,half,u) in f if u[j]>0]) for j in 1:4]
        any(isempty,weights) && return Fan[]
        cut_weights=unique([q-2 for (q,half,u) in f if half])
        attainable=falses(12)
        attainable[1]=true
        for s in 0:11, w in cut_weights
            s+w<=11 && attainable[s+1] && (attainable[s+w+1]=true)
        end
        corners=collect(Iterators.product(weights...))
        possible(r)=0<=r<=11 && attainable[r+1]
        function survives(t)
            q,half,u=t
            for j in 1:4
                u[j]==0 && continue
                any(z->possible(11-sum(z)+z[j]-(q-2)),corners) || return false
            end
            return !half || any(z->possible(11-sum(z)-(q-2)),corners)
        end
        remaining=filter(survives,f)
        length(remaining)==length(f) && return remaining
        f=remaining
    end
end

det3(a,b,c) = a[1]*(b[2]*c[3]-b[3]*c[2])-a[2]*(b[1]*c[3]-b[3]*c[1])+
              a[3]*(b[1]*c[2]-b[2]*c[1])

function det4(rows)
    minor(row,j) = ntuple(i->row[i < j ? i : i+1],3)
    return sum((-1)^(j-1)*rows[1][j]*
               det3(minor(rows[2],j),minor(rows[3],j),minor(rows[4],j)) for j in 1:4)
end

function replace_column(rows,j,targets)
    ntuple(i->ntuple(k->j == k ? targets[i] : rows[i][k],4),4)
end

function two_motif_catalogue()
    # Three different angular positions cannot sum to 360 degrees.
    roots = filter(u -> maximum(u) >= 2,parts(3))
    half = [u for k in 2:8 for u in parts(k)]
    targets = (360,360,360,180)
    result = Set{AngleSpec}()
    consistent_singular = 0
    for i in eachindex(roots), j in i+1:length(roots), h in half
        rows = ((1,1,1,1),roots[i],roots[j],h)
        d = det4(rows)
        p = ntuple(k -> det4(replace_column(rows,k,targets)),4)
        if d == 0
            # The first three rows are either independent, or already
            # inconsistent with their right-hand sides.
            if all(iszero,p)
                base = rows[1:3]
                rank_three = any(k -> det4((base...,ntuple(l -> Int(l==k),4))) != 0,1:4)
                rank_three && (consistent_singular += 1)
            end
            continue
        end
        angles = map(k->k//d,p)
        all(x->0<x<180,angles) || continue
        push!(result,ordered(angles))
    end
    return result,consistent_singular
end

const BOUNDS_SCALE = 10^12

function series_bounds(x, kind)
    term = x
    value = zero(x)
    for k in 0:23
        value += term
        term *= kind == :sin ? -x*x/((2k+2)*(2k+3)) : -x*x*(2k+1)/(2k+3)
    end
    return minmax(value,value+term)
end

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

const CutWord = Tuple{Vararg{Int}}
tipcode(q,half) = 2q + half
degree(code::Int) = code ÷ 2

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

const QUAD_SIDES = ntuple(i->(i,mod1(i+1,4)),4)
const Enclosure = Tuple{Rational{BigInt},Rational{BigInt}}
interval(x) = (big(x)//1,big(x)//1)
plus(a,b) = (a[1]+b[1],a[2]+b[2])
negative(a) = (-a[2],-a[1])
minus(a,b) = plus(a,negative(b))
times(a,b) = extrema(x*y for x in a for y in b)

function trig_sin(deg)
    deg = mod(deg,360)
    if deg >= 180
        return negative(trig_sin(deg-180))
    end
    return map(x -> big(x)//BOUNDS_SCALE,sin_enclosure(deg))
end

function determinant(a,b,c)
    u = times(a[1],minus(times(b[2],c[3]),times(b[3],c[2])))
    v = times(b[1],minus(times(a[2],c[3]),times(a[3],c[2])))
    w = times(c[1],minus(times(a[2],b[3]),times(a[3],b[2])))
    return plus(minus(u,v),w)
end

function quadrilateral_lengths(angles)
    directions = ntuple(i -> sum(j->180-angles[j],2:i;init=0//1),4)
    columns = map(a -> (interval(1),trig_sin(a+90),trig_sin(a)),directions)
    base = columns[1:3]
    det = determinant(base...)
    # Three distinct points on the unit circle are affinely independent.
    # If the numeric enclosure is too wide to establish this, retain the case.
    det[1] <= 0 <= det[2] && return nothing
    inverse = (inv(det[2]),inv(det[1]))
    origin = (interval(1),interval(0),interval(0))
    direction = map(negative,columns[4])
    cramer(j,rhs) = times(inverse,determinant(ntuple(i -> i == j ? rhs : base[i],3)...))
    # Normalize the perimeter to one; the free parameter is side 4's length.
    a = (ntuple(i->cramer(i,origin),3)...,interval(0))
    b = (ntuple(i->cramer(i,direction),3)...,interval(1))
    lo,hi = big(0)//1,big(1)//1
    for i in 1:3
        u,v = a[i][2],b[i][2]
        if iszero(v)
            u > 0 || return (a,b,(big(1)//1,big(0)//1))
        elseif v > 0
            lo = max(lo,-u/v)
        else
            hi = min(hi,-u/v)
        end
    end
    return a,b,(lo,hi)
end

function cyclic_orders(θ)
    return sort!(collect(Set((θ[1],θ[i],θ[j],θ[9-i-j])
                        for i in 2:4 for j in 2:4 if i != j && θ[i] <= θ[9-i-j])))
end

function quad_profiles(fans)
    queues(i) = sort!(unique(tipcode(q,half) for (q,half,u) in fans if u[i] > 0))
    corners = map(queues,1:4)
    marks = sort!(unique(q for (q,half,_) in fans if half))
    words = cut_words(marks)
    return [(tips=t,cuts=w) for t in Iterators.product(corners...)
            for remain in (19-sum(degree,t),) if 0 <= remain <= 7 for w in words[remain+1]]
end

struct HubTile
    role::Int
    left::Int
    right::Int
    caps::NTuple{4,Int}
    cut::Int
end

const LengthForm = NTuple{4,Int}
const SIDE_FORMS = ntuple(i->ntuple(j->Int(i==j),4),4)
other_corner(s,r) = sum(QUAD_SIDES[s])-r
incident_sides(r) = (mod1(r-1,4),r)
other_side(s,r) = sum(incident_sides(r))-s

function comparer(a,b,cell)
    cache = Dict{LengthForm,Tuple{Bool,Bool,Bool}}()
    function signs(c)
        return get!(cache,c) do
            f = reduce(plus,(times(interval(c[i]),a[i]) for i in 1:4))
            g = reduce(plus,(times(interval(c[i]),b[i]) for i in 1:4))
            l,u = plus(f,times(g,cell))
            (l<0,l<=0<=u,u>0)
        end
    end
    return signs
end

function hub_shapes(fans,degree)
    genuine = Set((q,r) for (q,_,u) in fans for r in 1:4 if u[r]>0)
    shapes = HubTile[]
    for role in 1:4
        (degree,role) in genuine || continue
        l,r = incident_sides(role)
        if degree == 9
            for k in 1:4
                role == k && continue
                caps = ntuple(i->i==role ? 9 : i==k ? 4 : 3,4)
                all(i->(caps[i],i) in genuine,1:4) || continue
                push!(shapes,HubTile(role,l,r,caps,0),HubTile(role,r,l,caps,0))
            end
        end
        caps = ntuple(i->i==role ? degree : 3,4)
        all(i->(caps[i],i) in genuine,1:4) || continue
        for k in (degree==9 ? (1:4) : (0:0))
            push!(shapes,HubTile(role,l,r,caps,k),HubTile(role,r,l,caps,k))
        end
    end
    return shapes
end

function make_join_test(fans,signs)
    fans_at(q,t) = [u for (d,h,u) in fans if d==q && h==t]
    truegenuine = Set((q,r) for (q,h,u) in fans if h for r in 1:4 if u[r]>0)
    contains(u,r,s) = u[r]>=1+Int(r==s) && u[s]>=1
    halves_have(q,r) = (q,r) in truegenuine
    pair_exists(q,r,s) = any(contains(u,r,s) for (d,_,u) in fans if d==q)
    compare(a,b) = signs(SIDE_FORMS[a].-SIDE_FORMS[b])

    function rim(q::HubTile,radial,extrole,extside)
        p = other_corner(radial,q.role)
        limb = other_side(radial,p)
        far = other_corner(limb,p)
        extfar = other_corner(extside,extrole)
        short,exact,long = compare(extside,limb)
        if q.cut == limb
            return short && halves_have(3,extfar)
        end
        d = q.caps[far]
        return (exact && pair_exists(d,far,extfar)) || (long && halves_have(d,far))
    end

    function equal_radius(p,ps,q,qs,pr,qr)
        d = p.caps[pr]
        d == q.caps[qr] && p.cut != ps && q.cut != qs || return false
        for u in fans_at(d,false)
            contains(u,pr,qr) || continue
            rem = [r for r in 1:4 for _ in 1:(u[r]-Int(r==pr)-Int(r==qr))]
            if d==3
                r = only(rem)
                a,b = incident_sides(r)
                (rim(p,ps,r,a) && rim(q,qs,r,b) ||
                 rim(p,ps,r,b) && rim(q,qs,r,a)) && return true
            else
                a,b = rem
                covers(tile,radial,role) = any(s -> rim(tile,radial,role,s),incident_sides(role))
                (covers(p,ps,a) && covers(q,qs,b) ||
                 covers(p,ps,b) && covers(q,qs,a)) && return true
            end
        end
        any(contains(u,pr,qr) for u in fans_at(d,true)) || return false
        # When the two genuine sectors exhaust a half fan, their rims
        # are opposite. With both rims whole they must fit one flat side.
        if d == 3
            a,b = other_side(ps,pr),other_side(qs,qr)
            if p.cut != a && q.cut != b
                return any(s -> begin
                    _,z,w = signs(SIDE_FORMS[s].-SIDE_FORMS[a].-SIDE_FORMS[b])
                    z || w
                end,1:4)
            end
        end
        return true
    end

    function unequal_radius(p,ps,q,qs,pr,qr)
        p.cut == ps && q.cut != qs && q.caps[qr]==3 || return false
        for u in fans_at(3,true)
            u[qr]>0 || continue
            r = only([r for r in 1:4 for _ in 1:(u[r]-Int(r==qr))])
            a,b = incident_sides(r)
            for (inner,tangent) in ((a,b),(b,a))
                rim(q,qs,r,inner) || continue
                _,exact,long = signs(SIDE_FORMS[tangent].+SIDE_FORMS[qs].-SIDE_FORMS[ps])
                k = other_corner(tangent,r)
                (exact && pair_exists(3,pr,k) || long && halves_have(3,pr)) && return true
            end
        end
        return false
    end

    return function (p,q)
        ps,qs = p.right,q.left
        pr,qr = other_corner(ps,p.role),other_corner(qs,q.role)
        short,exact,long = compare(ps,qs)
        return (exact && equal_radius(p,ps,q,qs,pr,qr) ||
                long && unequal_radius(p,ps,q,qs,pr,qr) ||
                short && unequal_radius(q,qs,p,ps,qr,pr))
    end
end

function minimum_cuts(fans,degree,signs)
    motifs = [u for (q,h,u) in fans if q==degree && !h]
    isempty(motifs) && return 100
    shapes = hub_shapes(fans,degree)
    choices = ntuple(r->findall(s->s.role==r,shapes),4)
    joins = make_join_test(fans,signs)
    next = [[j for j in eachindex(shapes) if joins(s,shapes[j])] for s in shapes]
    best = 100
    for u in motifs
        rare = argmin(map(n -> n==0 ? degree+1 : n,u))
        remaining = ntuple(r->u[r]-Int(r==rare),4)
        for first in choices[rare]
            memo = Dict{Tuple{Int,NTuple{4,Int}},Int}()
            function visit(prev,roles)
                return get!(memo,(prev,roles)) do
                    iszero(sum(roles)) && return first in next[prev] ? 0 : 100
                    answer = 100
                    for j in next[prev]
                        role = shapes[j].role
                        roles[role]>0 || continue
                        after = ntuple(i->roles[i]-Int(i==role),4)
                        answer = min(answer,Int(shapes[j].cut!=0)+visit(j,after))
                    end
                    answer
                end
            end
            best = min(best,Int(shapes[first].cut!=0)+visit(first,remaining))
        end
    end
    return best
end

function audit_hub_order(a; depth=4)
    data = quadrilateral_lengths(a)
    data === nothing && return nothing
    p,q,(lo,hi) = data
    fans = tile_budget_prune(a)
    any(x->x[1]==9&&x[2],fans) && return nothing
    unresolved = Tuple{Rational{BigInt},Rational{BigInt},Int,Int}[]
    function visit(l,u,k)
        signs = comparer(p,q,(l,u))
        c9 = minimum_cuts(fans,9,signs)
        c9>=100 && return
        c10 = minimum_cuts(fans,10,signs)
        c9>=4 && c10>=100 && return
        if k==0
            push!(unresolved,(l,u,c9,c10))
        else
            t = (l+u)/2
            visit(l,t,k-1)
            visit(t,u,k-1)
        end
    end
    visit(lo,hi,depth)
    return unresolved
end

function angle_spectra()
    catalogue, singular = two_motif_catalogue()
    survivors=sort!(collect(a for a in catalogue if
           has_witnesses(tile_budget_prune(a);require9=true,single=false)))
    @assert (length(catalogue),singular,length(survivors))==(73,0,26)
    println("initial=",length(catalogue),", consistent_singular=",singular,
            ", tile_budget=",length(survivors))
    roots = filter(u -> maximum(u) >= 2, parts(3))
    half = [u for k in 2:8 for u in parts(k)]
    systems = 0
    singular_inconsistent = 0
    for i in eachindex(roots), j in i+1:length(roots), h in half
        rows = ((1,1,1,1),roots[i],roots[j],h)
        systems += 1
        if det4(rows) == 0
            @assert any(k->det4(replace_column(rows,k,(360,360,360,180))) != 0,1:4)
            singular_inconsistent += 1
        end
    end
    @assert (systems,singular_inconsistent)==(58800,5820)
    println("angle systems=",systems,", singular inconsistent=",singular_inconsistent)
    half9 = [(a, counts) for a in survivors for (q,h,counts) in fan_types(a) if q==9 && h]
    @assert length(half9)==4
    @assert all(a->all(fan -> !(fan[1]==9 && fan[2]), tile_budget_prune(a)),survivors)
    for (a,counts) in half9
        println("Table 6: angles in units of pi ", a./180,", counts ",counts)
    end
    return survivors
end

# Verify the exact incidence certificates of Section 6.1. The row names in
# the appendix use corner roles 0,...,3 and role 4 for a straight incidence.
const LOWER3 = "degree3_lower"
const LOWER9 = "degree9_lower"
incidence_row(role, q, half) = string((role, q, Int(half)))
is_integer_field(value) = value isa Integer && !(value isa Bool)

function incidence_columns(profiles, fans)
    model = Dict{String,Int}[]
    for p in profiles
        col = Dict(LOWER3 => 5, LOWER9 => 1)
        for (corner, tip) in enumerate(p.tips)
            row = incidence_row(corner-1,degree(tip),isodd(tip))
            col[row] = get(col,row,0) + 1
        end
        for q in p.cuts
            row = incidence_row(4,q,true)
            col[row] = get(col,row,0) + 1
        end
        push!(model,col)
    end
    for (q,half,counts) in fans
        col = Dict{String,Int}()
        for (corner,n) in enumerate(counts)
            n == 0 || (col[incidence_row(corner-1,q,half)] = -n)
        end
        half && (col[incidence_row(4,q,true)] = -1)
        q == 3 && !half && (col[LOWER3] = -11)
        q == 9 && (col[LOWER9] = -228)
        push!(model,col)
    end
    return model
end

function certificate_index(path)
    records = read_json(path)
    @assert records isa AbstractVector
    @assert all(record -> is_integer_field(record["id"]), records)
    index = Dict(record["id"] => record for record in records)
    @assert length(index) == length(records) "Repeated spectrum in certificate file"
    return index
end

function verify_incidence_dual(model, ntiles, cert)
    known_rows = Set(row for col in model for row in keys(col))
    weights = Dict{String,BigInt}()
    for entry in cert["rows"]
        @assert length(entry) == 2
        row,value = entry
        @assert row in known_rows && !haskey(weights,row) && is_integer_field(value)
        weights[row] = value
    end
    @assert get(weights,LOWER3,0) >= 0 && get(weights,LOWER9,0) >= 0
    scale = cert["denominator"]
    @assert is_integer_field(scale) && scale > 0
    for (j,col) in enumerate(model)
        score = sum(get(weights,row,big(0))*n for (row,n) in col; init=big(0))
        @assert score >= (j <= ntiles ? scale : 0) (cert["id"],j)
    end
end

function verify_incidence_primal(model, ntiles, cert)
    totals = Dict{String,BigInt}()
    used = Set{Int}()
    tile_mass = big(0)
    for entry in cert["columns"]
        @assert length(entry) == 2
        j,value = entry
        @assert is_integer_field(j) && 1 <= j <= length(model) && !(j in used)
        @assert is_integer_field(value) && value > 0
        push!(used,j)
        mass = big(value)
        j <= ntiles && (tile_mass += mass)
        for (row,n) in model[j]
            totals[row] = get(totals,row,big(0)) + mass*n
        end
    end
    @assert tile_mass > 0 && pop!(totals,LOWER3,0) <= 0 && pop!(totals,LOWER9,0) <= 0
    @assert all(iszero,values(totals)) cert["id"]
end

function verify_incidence(spectra)
    directory = joinpath(data_root(),"quadrilaterals")
    rejected = certificate_index(joinpath(directory,"quad-flow-certificates.json"))
    retained = certificate_index(joinpath(directory,"quad-feasible.json"))
    @assert Set(keys(rejected)) == Set((8,9,17,26))
    @assert isdisjoint(keys(rejected),keys(retained))
    @assert union(keys(rejected),keys(retained)) == Set(1:26) == Set(eachindex(spectra))
    for (id,spectrum) in enumerate(spectra)
        fans = tile_budget_prune(spectrum)
        profiles = quad_profiles(fans)
        @assert !isempty(fans) && !isempty(profiles)
        model = incidence_columns(profiles,fans)
        if haskey(rejected,id)
            verify_incidence_dual(model,length(profiles),rejected[id])
        else
            verify_incidence_primal(model,length(profiles),retained[id])
        end
    end
    println("Integer dual exclusions: ", sort!(collect(keys(rejected))),
            " Exact feasible witnesses: ",length(retained))
    return sort!(collect(keys(retained)))
end

function check_hubs(angles,kept)
    visited = 0
    keptorders = Set{AngleSpec}()
    for i in kept
        spec = angles[i]
        for a in cyclic_orders(spec)
            visited += 1
            result = audit_hub_order(a)
            if result===nothing || !isempty(result)
                push!(keptorders,a)
                println("keep ",join(a,' '), result===nothing ? " half motif or unresolved chart" : " occupied intervals="*string(length(result)))
            end
        end
        flush(stdout)
    end
    expected = Set([(30,90,120,120),(30,120,90,120),(36,72,108,144),(36,72,144,108),
                    (36,108,72,144),(30,60,120,150),(30,60,150,120),(30,120,60,150)])
    @assert visited == 65 && keptorders == expected
    println("orders=",visited,", excluded=",visited-length(keptorders),", remaining=",length(keptorders))
end

end # module QuadrilateralEleven

module Neighborhoods

# Complete-fan and two-endpoint compatibility for congruent triangles.
# A side word records its two endpoints and its interior subdivisions.
# Reflections are allowed. All length comparisons use integer enclosures.
const Tip = UInt8
const Edge = NTuple{8,UInt8}
const Word = Tuple{UInt8,Tip,Tip,Tuple{Vararg{Tip}}}
struct Mode
    edges::Vector{Edge}
    lengths::Vector{NTuple{2,Int}}
end
Base.length(m::Mode)=length(m.edges)
Base.iterate(m::Mode,state...)=iterate(m.edges,state...)
Base.getindex(m::Mode,i)=m.edges[i]
Base.first(m::Mode)=first(m.edges)
Base.last(m::Mode)=last(m.edges)
const Sector = Tuple{UInt8,Edge,Edge}
const Profile = NTuple{3,Int}
const Fan = NTuple{4,Int}
const SIDEROLES = ((2,3),(3,1),(1,2))
const SCALE = 100_000_000

site(q,flat) = Tip(2q+flat)
degree(t) = Int(t) ÷ 2
isflat(t) = isodd(t)
weight(t) = degree(t)-2
reverse_edge(e) = (e[2],e[1],e[3],e[5],e[4],e[6],e[8],e[7])
swap_banks(e) = (e[1],e[2],e[6],e[7],e[8],e[3],e[4],e[5])

function series_enclosure(x, kind)
    term=x
    value=zero(x)
    for k in 0:23
        value+=term
        term*=kind==:sin ? -x*x/((2k+2)*(2k+3)) : -x*x*(2k+1)/(2k+3)
    end
    minmax(value,value+term)
end
const PI_ENCLOSURE=let
    a,b=series_enclosure(big(1)//5,:atan)
    c,d=series_enclosure(big(1)//239,:atan)
    (16a-4d,16b-4c)
end
function sin_bounds(angle)
    angle==90 && return (1//1,1//1)
    lo,hi=PI_ENCLOSURE .* (angle/180)
    lo>=0 && hi<PI_ENCLOSURE[1]/2 || error("Expected acute input")
    (series_enclosure(lo,:sin)[1],series_enclosure(hi,:sin)[2])
end
function normalized_bounds(a)
    u=sin_bounds(a)
    b=sin_bounds(90-a)
    lower(t)=floor(Int,SCALE*t)
    upper(t)=ceil(Int,SCALE*t)
    ((SCALE,SCALE),(lower(b[1]/u[2]),upper(b[2]/u[1])),(lower(1/u[2]),upper(1/u[1])))
end

const EXTRA_CASES = [
    (:B, 2//11, (4,5,13), 0, 0),
    (:B, 1//8, (2,5,9), 0, 0),
    (:B, 3//17, (3,4,10), 0, 0),
    (:A, 1//6, (3,4,11), 0, 0),
    (:C, 1//8, (3,5,16), 9849, 4),
    (:C, 4//27, (4,5,18), 3901, 4),
    (:C, 5//33, (5,6,22), 3901, 4),
    (:C, 1//18, (1,5,12), 9895, 4),
    (:C, 1//7, (3,4,14), 3901, 4),
    (:C, 1//21, (1,6,14), 10956, 5),
    (:C, 1//15, (1,4,10), 16167, 5),
    (:C, 2//21, (2,5,14), 10164, 4)
]

extra_name(family, x) = string(family, "_", numerator(x), "_over_", denominator(x))

# Integer ratios in increasing angular order.
const NONRIGHT = Dict(
    "C15"=>(1,3,8), "A90/7"=>(1,4,9), "A45/2"=>(1,2,5),
    "A360/13"=>(2,3,8), "B12"=>(1,6,8), "B180/11"=>(1,4,6),
    "B180/7"=>(1,2,4), "B30"=>(2,3,7), "C20"=>(1,2,6), "C24"=>(2,3,10),
    "36,72,72"=>(1,2,2),
    (extra_name(family, x) => angles for (family,x,angles,_,_) in EXTRA_CASES)...
)
function angle_lengths(shape)
    unit=180//sum(shape)
    sins=map(shape) do u
        d=unit*u
        sin_bounds(min(d,180-d))
    end
    u=sins[1]
    ntuple(3) do j
        j==1 && return (SCALE,SCALE)
        (floor(Int,SCALE*sins[j][1]/u[2]),ceil(Int,SCALE*sins[j][2]/u[1]))
    end
end

caseparity(theta)=haskey(NONRIGHT,theta) ? (0,0,0) : theta=="22.5" ? (0,0,1) : theta=="36" ? (0,1,1) : (0,1,0)

# All are rigorous integer enclosures in units of 1/SCALE. For 30 degrees
# keep the hypotenuse exactly 2, permitting two short sides of length 1.
function shape_input(theta)
    scale = SCALE
    if theta == "22.5"
        lo2 = isqrt(2scale^2)
        loh = isqrt(4scale^2+2scale*lo2)
        hih = isqrt(4scale^2+2scale*(lo2+1))+1
        return (1,3,4), ((scale,scale),(scale+lo2,scale+lo2+1),(loh,hih))
    elseif theta == "30"
        lo3 = isqrt(3scale^2)
        return (1,2,3), ((scale,scale),(lo3,lo3+1),(2scale,2scale))
    elseif theta == "18"
        lo5 = isqrt(5scale^2)
        loh, hih = scale+lo5, scale+lo5+1
        return (1,4,5), ((scale,scale),(isqrt(loh^2-scale^2),isqrt(hih^2-scale^2)+1),(loh,hih))
    end
    if theta=="36"
        return (2,3,5),normalized_bounds(36//1)
    elseif theta=="270/7"
        return (3,4,7),normalized_bounds(270//7)
    end
    haskey(NONRIGHT,theta) && return NONRIGHT[theta],angle_lengths(NONRIGHT[theta])
    error("Unknown triangle: $theta")
end

function angular_fans(a,N)
    table = Dict{Tip,Vector{Fan}}()
    for flat in 0:1, q in 3:(N-flat), x in 0:(q-flat), y in 0:(q-flat-x)
        z=q-flat-x-y
        x*a[1]+y*a[2]+z*a[3] == (2-flat)*sum(a) || continue
        push!(get!(table,site(q,flat),Fan[]),(flat,x,y,z))
    end
    table
end

function allowed_pairs(fans)
    allowed = Set{Tuple{Tip,UInt8,UInt8}}()
    for (t,types) in fans, f in types, a in UInt8(0):UInt8(3), b in UInt8(0):UInt8(3)
        f[1+a]>=1+Int(a==b) && f[1+b]>=1 && push!(allowed,(t,a,b))
    end
    allowed
end

function cut_words(cut_tips,maxweight,maxcuts)
    words = [Tuple{Vararg{Tip}}[] for _ in 0:maxweight]
    function insert(prefix,w)
        push!(words[w+1],prefix)
        length(prefix) == maxcuts && return
        for t in cut_tips
            after=w+weight(t)
            after<=maxweight && insert((prefix...,t),after)
        end
    end
    insert((),0)
    words
end

function side_modes(word,bounds,pairs,parity)
    side,t1,t2,cuts = word
    r1,r2 = SIDEROLES[side]
    tips = (t1,cuts...,t2)
    roles = (UInt8(r1),ntuple(_->UInt8(0),length(cuts))...,UInt8(r2))
    options = Vector{Vector{Edge}}()
    for j in 1:(length(tips)-1)
        x,y = tips[j],tips[j+1]
        a,b = roles[j],roles[j+1]
        opts=Edge[]
        for t in UInt8(1):UInt8(3)
            (!isflat(x)||!isflat(y)) && parity[side]!=parity[t] && continue
            u,v=SIDEROLES[t]
            for r in (UInt8(0),UInt8(u),UInt8(v)), s in (UInt8(0),UInt8(u),UInt8(v))
                (r==s && r!=0) && continue
                (x,a,r) in pairs && (y,b,s) in pairs || continue
                push!(opts,(x,y,side,a,b,t,r,s))
            end
        end
        isempty(opts) && return Mode[]
        push!(options,opts)
    end
    llo,lhi=bounds[side]
    result=Mode[]
    trail=Edge[]
    function visit(k,flo,fhi,ulimit,flexible)
        flo<=lhi || return
        if k>length(options)
            if flexible
                flo<lhi && ulimit>llo || return
            else
                fhi>=llo && flo<=lhi || return
            end
            lengths=map(trail) do e
                low,high=bounds[e[6]]
                e[7]!=0 && e[8]!=0 ? (low,high) : (0,high)
            end
            push!(result,Mode(copy(trail),lengths))
            return
        end
        for e in options[k]
            low,high=bounds[e[6]]
            whole=e[7]!=0 && e[8]!=0
            push!(trail,e)
            visit(k+1,flo+(whole ? low : 0),fhi+(whole ? high : 0),ulimit+high,flexible||!whole)
            pop!(trail)
        end
    end
    visit(1,0,0,0,false)
    result
end

function place_prototypes(fans,bounds,N,parity)
    pairs=allowed_pairs(fans)
    tips=ntuple(role->sort!([t for (t,fs) in fans if any(f->f[1+role]>0,fs)]),3)
    cut_tips=sort!(filter(isflat,collect(keys(fans))))
    words=Word[]
    modes=Vector{Mode}[]
    ids=Dict{Word,Int}()
    maxweight=N-sum(weight(first(x)) for x in tips)
    wordlists=ntuple(3) do s
        maxcuts=last(bounds[s])==first(bounds[s])&&last(bounds[s])%SCALE==0 ?
            div(last(bounds[s]),SCALE) : cld(last(bounds[s]),SCALE)
        cut_words(cut_tips,maxweight,maxcuts)
    end
    function wordindices(s,ts,w)
        u,v=SIDEROLES[s]
        entries=Int[]
        for cuts in wordlists[s][w+1]
            key=(UInt8(s),ts[u],ts[v],cuts)
            ix=get!(ids,key) do
                fits=side_modes(key,bounds,pairs,parity)
                isempty(fits) && return 0
                push!(words,key)
                push!(modes,fits)
                return length(words)
            end
            ix>0 && push!(entries,ix)
        end
        entries
    end
    ps=Profile[]
    for ts in Iterators.product(tips...)
        left=N-sum(weight,ts)
        left>=0 || continue
        lists=ntuple(s->[wordindices(s,ts,w) for w in 0:left],3)
        for i in 0:left, j in 0:(left-i)
            for p in Iterators.product(lists[1][i+1],lists[2][j+1],lists[3][left-i-j+1])
                push!(ps,p)
            end
        end
    end
    words,modes,ps
end

edge_at_start(m)=first(m)
edge_at_end(m)=reverse_edge(last(m))

function fan_sectors(words,modes,profiles)
    sectors = Dict{Tip,Set{Sector}}()
    firstports=[unique(map(edge_at_start,ms)) for ms in modes]
    lastports=[unique(map(edge_at_end,ms)) for ms in modes]
    for p in profiles, role in 1:3
        a,b=filter(!=(role),1:3)
        es=role==SIDEROLES[a][1] ? firstports[p[a]] : lastports[p[a]]
        fs=role==SIDEROLES[b][1] ? firstports[p[b]] : lastports[p[b]]
        for e in es,f in fs
            @assert e[1]==f[1]
            out=get!(sectors,e[1],Set{Sector}())
            push!(out,(UInt8(role),e,f),(UInt8(role),f,e))
        end
    end
    for (w,ms) in zip(words,modes), m in ms, j in 1:length(w[4])
        e,f=reverse_edge(m[j]),m[j+1]
        out=get!(sectors,e[1],Set{Sector}())
        push!(out,(UInt8(0),e,f),(UInt8(0),f,e))
    end
    sectors,firstports,lastports
end

is_internal_cross(e,p)=e[4]!=0 && e[7]!=0 && p[e[3]]!=p[e[6]]

function extend_fan!(out,byleft,failures,path,right,left,close,parity,quota)
    quota-=is_internal_cross(right,parity)
    quota>=0 || return false
    if iszero(sum(left))
        right==close || return false
        union!(out,path)
        return true
    end
    key=(right,left,quota)
    key in failures && return false
    candidates=get(byleft,swap_banks(right),nothing)
    if candidates !== nothing
        for n in candidates
            r=n[1]+1
            left[r]>0 || continue
            push!(path,n)
            answer=extend_fan!(out,byleft,failures,path,n[3],ntuple(j->left[j]-Int(j==r),4),close,parity,quota)
            pop!(path)
            answer && return true
        end
    end
    push!(failures,key)
    false
end

function supported_sectors(sectors,fans,parity)
    keep=Dict{Tip,Set{Sector}}()
    for tip in sort!(collect(keys(sectors)))
        ss=sectors[tip]
        byleft=Dict{Edge,Vector{Sector}}()
        for s in sort!(collect(ss))
            push!(get!(()->Sector[],byleft,s[2]),s)
        end
        out=Set{Sector}()
        failures=Set{Tuple{Edge,Fan,Int}}()
        path=Sector[]
        for first_left in sort!(collect(keys(byleft)))
            starts=byleft[first_left]
            empty!(failures)
            close=swap_banks(first_left)
            for s in starts
                s in out && continue
                role=s[1]+1
                push!(path,s)
                for f in fans[tip]
                    f[role]>0 || continue
                    left=ntuple(j->f[j]-Int(j==role),4)
                    extend_fan!(out,byleft,failures,path,s[3],left,close,parity,Int(isflat(tip))) && break
                end
                pop!(path)
            end
        end
        keep[tip]=out
    end
    keep
end

function compatible_tiles!(modes,profiles,support)
    used=[falses(length(ms)) for ms in modes]
    endpoints=[[(edge_at_start(m),edge_at_end(m)) for m in ms] for ms in modes]
    function corner(r,e,f)
        valid=get(support,e[1],nothing)
        valid !== nothing && (r,e,f) in valid
    end
    filter!(profiles) do p
        any(i->isempty(modes[i]),p) && return false
        s1,s2,s3=map(i->endpoints[i],p)
        good=false
        entries=[findall(j->corner(3,u,s2[j][1]),eachindex(s2)) for (_,u) in s1]
        exits=[findall(k->corner(1,u,s3[k][1]),eachindex(s3)) for (_,u) in s2]
        for (i, (a,_)) in pairs(s1), j in entries[i], k in exits[j]
            corner(2,s3[k][2],a) || continue
            good=true
            used[p[1]][i]=true
            used[p[2]][j]=true
            used[p[3]][k]=true
        end
        good
    end
    for (ms,allowed) in zip(modes,used)
        deleteat!(ms,findall(!,allowed))
    end
    nothing
end

function iteration!(words,modes,profiles,fans,bounds,parity)
    used=falses(length(words))
    for p in profiles,id in p
        used[id]=true
    end
    for (id,ms) in pairs(modes)
        used[id] || empty!(ms)
    end
    hulls=Dict{Edge,NTuple{2,Int}}()
    for ms in modes,m in ms,(i,e) in enumerate(m.edges)
        u,v=m.lengths[i]
        for k in (e,reverse_edge(e))
            x,y=get(hulls,k,(u,v))
            hulls[k]=(min(x,u),max(y,v))
        end
    end
    moved=false
    for (w,ms) in zip(words,modes)
        low,high=bounds[w[1]]
        filter!(ms) do m
            for (i,e) in enumerate(m.edges)
                peer=get(hulls,swap_banks(e),nothing)
                peer===nothing && return false
                a,b=m.lengths[i]
                lo,hi=max(a,peer[1]),min(b,peer[2])
                lo<=hi || return false
                moved |= lo!=a || hi!=b
                m.lengths[i]=(lo,hi)
            end
            total_low=sum(first,m.lengths)
            total_high=sum(last,m.lengths)
            total_low<=high && total_high>=low || return false
            for i in eachindex(m.lengths)
                a,b=m.lengths[i]
                lo=max(a,low-(total_high-b))
                hi=min(b,high-(total_low-a))
                lo<=hi || return false
                moved |= lo!=a || hi!=b
                m.lengths[i]=(lo,hi)
            end
            true
        end
    end
    filter!(p->all(i->!isempty(modes[i]),p),profiles)
    isempty(profiles) && return moved
    sectors,firstports,lastports=fan_sectors(words,modes,profiles)
    support=supported_sectors(sectors,fans,parity)
    for (w,ms) in zip(words,modes)
        filter!(ms) do m
            for j in 1:length(w[4])
                e,f=reverse_edge(m[j]),m[j+1]
                (0,e,f) in support[e[1]] || return false
            end
            true
        end
    end
    compatible_tiles!(modes,profiles,support)
    moved
end

function joint_geometry(theta,N)
    a,bounds=shape_input(theta)
    fans=angular_fans(a,N)
    parity=caseparity(theta)
    words,modes,profiles=place_prototypes(fans,bounds,N,parity)
    previous=(-1,-1)
    moved=true
    for _ in 1:20
        cur=(length(profiles),sum(length,modes))
        cur==previous && !moved && break
        previous=cur
        moved=iteration!(words,modes,profiles,fans,bounds,parity)
        isempty(profiles) && break
    end
    support=supported_sectors(first(fan_sectors(words,modes,profiles)),fans,parity)
    ep=[[(edge_at_start(m),edge_at_end(m)) for m in ms] for ms in modes]
    ok(r,e,f)=(UInt8(r),e,f) in support[e[1]]
    # Give each realized side mode a unique integer identifier.
    ws=Word[]; ms=Mode[]; ids=[Int[] for w in words]
    for (id,l) in enumerate(modes),m in l
       push!(ws,words[id]);push!(ms,m);push!(ids[id],length(ms))
    end
    tris=NTuple{3,Int}[]
    for p in profiles
        sides=map(i->ep[i],p)
        t12=[findall(j->ok(3,x[2],sides[2][j][1]),eachindex(sides[2])) for x in sides[1]]
        t23=[findall(k->ok(1,y[2],sides[3][k][1]),eachindex(sides[3])) for y in sides[2]]
        for i in eachindex(sides[1]), j in t12[i], k in t23[j]
           ok(2,sides[3][k][2],sides[1][i][1]) || continue
           push!(tris,(ids[p[1]][i],ids[p[2]][j],ids[p[3]][k]))
        end
    end
    println(theta," ",N," triangles=",length(tris)," modes=",length(ms)," sectors=",sum(length,values(support);init=0))
    flush(stdout)
    ws,ms,tris,support,fans,parity
end
const Port = NTuple{3,Edge}
# Port data = center segment plus the two *other* rays of its tile at its ends.
# Reverse traversal swaps the outer rays. The opposite tile exchanges banks.
function polygon_ports(modes,tri)
    sites=Edge[e for i in tri for e in modes[i]]
    # Every source edge record follows the positive cyclic order of boundary roles 2->3->1->2.
    [begin
        e = sites[j]
        x,y = reverse_edge(sites[mod1(j-1,n)]),sites[mod1(j+1,n)]
        f = reverse_edge(e)
        e < f || (e==f && x<=y) ? (e,x,y) : (f,y,x)
    end for n in (length(sites),) for j in eachindex(sites)]
end

# Regression check on the independently generated table. These numbers never enter
# the search, the length tests, or the fan compatibility decisions.
const PUBLISHED_RESULTS = Dict(
    ("C15",13) => (27578,6,0,nothing),
    ("A90/7",13) => (15133,5,146,-5//36),
    ("A45/2",13) => (75880,8,4,-1//42),
    ("A360/13",13) => (11509,3,0,nothing),
    ("B12",13) => (611,1,191,-5//36),
    ("B180/11",13) => (17109,7,16,-5//36),
    ("B180/7",13) => (104091,5,0,nothing),
    ("B30",13) => (8575,3,7,-1//42),
    ("C20",13) => (54040,7,0,nothing),
    ("C24",13) => (10800,4,0,nothing),
    ("18",13) => (86938,6,0,nothing),
    ("22.5",13) => (119593,11,0,nothing),
    ("30",13) => (137754,9,0,nothing),
    ("36",13) => (0,0,0,nothing),
    ("270/7",13) => (0,0,0,nothing),
    ("18",15) => (166441,4,0,nothing),
    ("22.5",15) => (168385,3,0,nothing),
    ("30",15) => (20,2,0,nothing),
    ("18",17) => (247238,3,0,nothing),
    ("22.5",17) => (47272,2,0,nothing),
    ("B180/7",11) => (33612,13,0,nothing),
    ("36,72,72",11) => (94136,4,0,nothing),
    ((extra_name(family, x), 13) => (initial, rounds, 0, nothing)
     for (family,x,_,initial,rounds) in EXTRA_CASES)...
)
expected_result(shape::AbstractString, N) = PUBLISHED_RESULTS[(shape, N)]

function check_output(shape,N,initial,rounds,kept,maximum_curvature)
    actual=(initial,rounds,kept,maximum_curvature)
    @assert actual==expected_result(shape,N) "Unexpected enumeration result: $shape N=$N gives $actual"
    println("RESULT ",shape," ",N," ",initial," ",rounds," ",kept," ",
            isnothing(maximum_curvature) ? "empty" : maximum_curvature)
end

function tile_curvature(modes, triangle)
    sites = [edge[1] for side in triangle for edge in modes[side]]
    1 - length(sites)//2 + sum(t -> 1//degree(t), sites)
end

function pair_prune(theta,N)
    words,ms,tris,starter,fans,parity=joint_geometry(theta,N)
    if isempty(tris)
        check_output(theta,N,0,0,0,nothing)
        return true
    end
    initial=length(tris)
    for pass in 1:30
        ports=Port[]
        indices=Dict{Port,Int}()
        rays=Dict{Edge,Vector{Int}}()
        pieces=Vector{Vector{Int}}(undef,length(tris))
        states=Dict{Tip,Set{Sector}}()
        for (i,tr) in enumerate(tris)
            pieces[i]=map(polygon_ports(ms,tr)) do s
                get!(indices,s) do
                    id=length(ports)+1
                    push!(ports,s)
                    push!(get!(Vector{Int},rays,s[1]),id)
                    if s[1] != reverse_edge(s[1])
                        push!(get!(Vector{Int},rays,reverse_edge(s[1])),id)
                    end
                    for (edge,outer) in ((s[1],s[2]),(reverse_edge(s[1]),s[3]))
                        sext=get!(Set{Sector},states,edge[1])
                        push!(sext,(edge[4],edge,outer),(edge[4],outer,edge))
                    end
                    id
                end
            end
        end
        after=Dict{Edge,Vector{Sector}}()
        for ss in values(states),s in ss
            push!(get!(Vector{Sector},after,s[2]),s)
        end
        # Does a path of remaining sectors return to the required ray?
        memo=Dict{Tuple{Edge,Edge,Fan,Int},Bool}()
        function can(close,right,rem,quota)
            quota-=is_internal_cross(right,parity)
            quota<0 && return false
            sum(rem)==0 && return close==right
            key=(close,right,rem,quota)
            haskey(memo,key) && return memo[key]
            ok=false
            for u in get(after,swap_banks(right),Sector[])
                rid=u[1]+1
                if rem[rid]>0 && can(close,u[3],ntuple(i->rem[i]-Int(i==rid),4),quota)
                    ok=true
                    break
                end
            end
            length(memo)>3_000_000 && empty!(memo)
            memo[key]=ok
            return ok
        end
        pm=Dict{Tuple{Edge,Edge,Edge},Bool}()
        function closed_pair(e,x,y)
            # Source sector (x,e), paired sector (swap(e),y).
            key=(e,x,y)
            haskey(pm,key) && return pm[key]
            ok=false
            for f in fans[e[1]]
                rem=ntuple(i->f[i]-Int(i==1+e[4])-Int(i==1+e[7]),4)
                minimum(rem)<0 && continue
                if can(swap_banks(x),y,rem,Int(isflat(e[1]))-is_internal_cross(e,parity))
                    ok=true
                    break
                end
            end
            pm[key]=ok
            ok
        end
        keep=falses(length(ports))
        for (i,(e,x,y)) in enumerate(ports)
            keep[i] && continue
            mate=swap_banks(e)
            for j in get(rays,mate,Int[])
                f,a,b=ports[j]
                if (f==mate && closed_pair(e,x,a) && closed_pair(reverse_edge(e),y,b)) ||
                   (reverse_edge(f)==mate && closed_pair(e,x,b) && closed_pair(reverse_edge(e),y,a))
                    keep[i]=keep[j]=true
                    break
                end
            end
        end
        old=length(tris)
        tris=tris[[all(k->keep[k],p) for p in pieces]]
        kmax=isempty(tris) ? -1 : maximum(tr -> tile_curvature(ms, tr), tris)
        println("pairs pass ",pass," ",old," -> ",length(tris)," sigs ",length(ports)," kmax ",kmax)
        flush(stdout)
        if kmax<0
            check_output(theta,N,initial,pass,length(tris),isempty(tris) ? nothing : kmax)
            return true
        end
        if old==length(tris)
            if N==12
                witness=any(tris) do tr
                    all(k->length(ms[k])==1 && ms[k][1][1]==site(6,0) && ms[k][1][2]==site(6,0),tr)
                end
                @assert witness "The ordinary six-valent tiling must survive"
            end
            if N==8
                witness=any(tris) do tr
                    map(k->length(ms[k]),tr)==(2,1,1) &&
                    all(k->all(e->e[1]==site(4,1) && e[2]==site(4,1),ms[k]),tr)
                end
                @assert witness "The staggered-strip example must survive"
            end
            return false
        end
    end
    false
end


struct DoubleCase
    name::String
    bounds::NTuple{3,Tuple{Int,Int}}
    ranks::NTuple{3,Int}
    unpartitioned::Bool
end
Base.show(io::IO, c::DoubleCase)=print(io,c.name)
struct OrderedBounds
    case::DoubleCase
end
Base.getindex(bounds::OrderedBounds,i)=bounds.case.bounds[i]
caseparity(::DoubleCase)=(0,0,0)
shape_input(c::DoubleCase)=(c, OrderedBounds(c))
function angular_fans(::DoubleCase, n)
    @assert n==11
    fans=Dict{Tip,Vector{Fan}}()
    for f in Fan[(0,4,2,1),(0,2,2,2),(0,0,2,3),(1,3,1,0),(1,1,1,1)]
        push!(get!(fans,site(sum(f),f[1]),Fan[]),f)
    end
    fans
end

function side_modes(word,b::OrderedBounds,pairs,parity)
    c=b.case
    modes=side_modes(word,c.bounds,pairs,parity)
    !c.unpartitioned && return modes
    rank=c.ranks[word[1]]
    filter!(modes) do mode
        edges=mode.edges
        full(e)=e[7]!=0 && e[8]!=0
        if length(edges)==1
            opposite=c.ranks[only(edges)[6]]
            return full(only(edges)) ? rank==opposite : rank<opposite
        end
        # A partition into complete shorter sides has been excluded on this branch.
        all(full,edges) && return false
        fixed=[c.ranks[e[6]] for e in edges if full(e)]
        any(>=(rank),fixed) && return false
        # Two complete pieces of which one is not shortest sum to >= a_min+a_mid.
        return length(fixed)<2 || all(==(1),fixed)
    end
end

sq(n)=let l=isqrt(n*SCALE^2); (l,l+Int(l^2!=n*SCALE^2)) end
kbound(k)=(k*SCALE,k*SCALE)
halfroot(n)=let (a,b)=sq(n); (fld(a-SCALE,2),cld(b-SCALE,2)) end
# In the abstract order tests normalize longest side to 3. Uniform intervals
# are intentionally broad; removing geometry using the inequalities above is sound.
const LOOSE_LENGTH_BOUNDS = ntuple(i->(0,3*SCALE),3)
const DOUBLE_CASES = [
    DoubleCase("order_acb",LOOSE_LENGTH_BOUNDS,(1,3,2),true),
    DoubleCase("order_abc",LOOSE_LENGTH_BOUNDS,(1,2,3),true),
    DoubleCase("order_bac",LOOSE_LENGTH_BOUNDS,(2,1,3),true),
    DoubleCase("length_1_2_sqrt6",(kbound(2),kbound(1),sq(6)),(2,1,3),false),
    DoubleCase("length_1_halfroot17_2",(halfroot(17),kbound(1),kbound(2)),(2,1,3),false),
    DoubleCase("length_1_3_sqrt12",(kbound(3),kbound(1),sq(12)),(2,1,3),false),
    DoubleCase("length_1_halfroot37_3",(halfroot(37),kbound(1),kbound(3)),(2,1,3),false)
]
const DOUBLE_EXPECTED = Dict(
    "order_acb"=>(4924,3,0,nothing), "order_abc"=>(1392,2,0,nothing),
    "order_bac"=>(4556,2,4,-2//15),
    "length_1_2_sqrt6"=>(6304,3,0,nothing),
    "length_1_halfroot17_2"=>(6595,3,0,nothing),
    "length_1_3_sqrt12"=>(5801,3,0,nothing),
    "length_1_halfroot37_3"=>(5649,3,0,nothing))

function expected_result(c::DoubleCase, N)
    N == 11 || throw(ArgumentError("Double-angle cases require N=11"))
    DOUBLE_EXPECTED[c.name]
end

const FIXED_BATCHES = [
  [("36",13), ("270/7",13), ("30",15), ("B12",13), ("B30",13), ("C24",13), ("A360/13",13), ("A90/7",13), ("18",17)],
  [("B180/11",13), ("C15",13), ("C20",13), ("A45/2",13), ("22.5",13), ("18",15)],
  [("22.5",17), ("18",13), ("B180/7",13), ("30",13), ("22.5",15)]
]

const BASIC_CASES = vcat(FIXED_BATCHES...)
const ENDPOINT_CASES = [("B180/7", 11), ("36,72,72", 11)]

function check_cases(cases)
    for (shape, N) in cases
        println("Checking ", shape, " with N=", N)
        flush(stdout)
        pair_prune(shape, N) || error("No exclusion for $shape with N=$N")
        GC.gc()
    end
end

function check_extras()
    for (family, x, angles, _, _) in EXTRA_CASES
        beta = family == :A ? 1//3 - 2x/3 :
               family == :B ? 1//2 - 3x/2 : 1//3 - x
        @assert (x, beta, 1-x-beta) == map(a -> a//sum(angles), angles)
        @assert gcd(angles...) == 1 && issorted(angles)
        @assert caseparity(extra_name(family, x)) == (0,0,0)
    end
    check_cases((extra_name(family, x), 13) for (family, x, _, _, _) in EXTRA_CASES)
end

function check_initial_b12()
    _, modes, triangles, _, _, _ = joint_geometry("B12", 13)
    curvature = maximum(tr -> tile_curvature(modes, tr), triangles)
    @assert length(triangles) == 611 && curvature == -5//36
    println("B12 13 round=0 initial=", length(triangles), " kmax=", curvature)
end

function fixed(args)
    if isempty(args)
        check_cases(BASIC_CASES)
        check_extras()
        check_initial_b12()
    elseif length(args) == 1 && only(args) in ("1", "2", "3")
        check_cases(FIXED_BATCHES[parse(Int, only(args))])
    elseif args == ["extra"]
        check_extras()
    elseif args == ["initial"]
        check_initial_b12()
    else
        throw(ArgumentError("fixed accepts no arguments, a batch number 1--3, extra, or initial"))
    end
end

function neighbors(args)
    if isempty(args)
        check_cases(BASIC_CASES)
    elseif args == ["--control"]
        for (shape, N) in (("18",12), ("30",12), ("C15",12), ("18",8))
            !pair_prune(shape, N) || error("The tiling control $shape with N=$N was excluded")
            GC.gc()
        end
        println("All four tiling controls survived the full iteration.")
    elseif length(args) == 2
        shape = replace(args[1], r"^R" => "")
        candidate = (shape, parse(Int, args[2]))
        candidate in BASIC_CASES || throw(ArgumentError("Choose a listed fixed triangle and neighbor number"))
        check_cases([candidate])
    else
        throw(ArgumentError("neighbors accepts no arguments, --control, or SHAPE N"))
    end
end

function dispatch(command::AbstractString, args)
    if command == "fixed"
        fixed(args)
    elseif command == "neighbors"
        neighbors(args)
    elseif command == "double-angle"
        isempty(args) || throw(ArgumentError("double-angle takes no arguments"))
        check_cases((c, 11) for c in DOUBLE_CASES)
    elseif command == "endpoints"
        if isempty(args)
            check_cases(ENDPOINT_CASES)
        elseif length(args) == 1 && (only(args), 11) in ENDPOINT_CASES
            check_cases([(only(args), 11)])
        else
            throw(ArgumentError("endpoints accepts no arguments, B180/7, or 36,72,72"))
        end
    else
        throw(ArgumentError("Unknown neighborhood command: $command"))
    end
    return nothing
end

end # module Neighborhoods

const HELP = """
Usage: julia --startup-file=no --threads=1 reductions.jl COMMAND [ARGUMENTS]

  all                     Run every reduction and all four tiling controls (default).
  angles                  Enumerate parameters, degree budgets and radial chains.
  quad13                  Screen all 84 spectra and independently verify Table 4.
  quad11                  Check spectra, both kinds of certificates and cyclic orders.
  fixed [1|2|3|extra|initial]
                          Check all fixed triangles or select a batch.
  neighbors [SHAPE N]     Check all twenty basic cases or select a listed case.
  neighbors --control     Verify the four positive tiling controls.
  double-angle            Check all seven double-angle models at N=11.
  endpoints [SHAPE]       Check both endpoints, or select B180/7 or 36,72,72.

The quad11 command reads the installed electronic appendix from TILING_DATA
or the data directory beside this program. See appendix.jl for installation.
"""

function main(args=ARGS)
    command = isempty(args) ? "all" : first(args)
    rest = isempty(args) ? String[] : args[2:end]
    if command in ("--help","-h","help")
        print(HELP)
    elseif command in ("fixed","neighbors","double-angle","endpoints")
        Neighborhoods.dispatch(command,rest)
    else
        isempty(rest) || throw(ArgumentError("$command takes no further arguments"))
        if command == "all"
            for name in ("angles","quad13","quad11","fixed","double-angle","endpoints")
                main([name])
            end
            main(["neighbors","--control"])
        elseif command == "angles"
            AngleSpectra.main()
        elseif command == "quad13"
            QuadrilateralThirteen.check_spectra()
            QuadrilateralThirteen.check_chain_bounds()
        elseif command == "quad11"
            spectra = QuadrilateralEleven.angle_spectra()
            kept = QuadrilateralEleven.verify_incidence(spectra)
            QuadrilateralEleven.check_hubs(spectra,kept)
        else
            throw(ArgumentError("Unknown reduction: $command. Run with --help for usage."))
        end
    end
    return nothing
end

end # module Reductions

if abspath(PROGRAM_FILE) == @__FILE__
    Reductions.main()
end
