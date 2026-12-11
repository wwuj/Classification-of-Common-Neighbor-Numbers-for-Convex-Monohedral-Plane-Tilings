# Section 7. The two terminal right triangles with 11 neighbors.
# Geometry generation is shared by the archived-matrix checks and the optional optimizer.
include(joinpath(@__DIR__, "appendix.jl"))

module TerminalGeometry

# The geometric enumeration emits integral rows shared by the matrix writer and
# the optional HiGHS search. Roles 1, 2, 3 are the right, middle, and smallest
# angles; sides 1, 2, 3 are the short leg, long leg, and hypotenuse.
struct M30 end                     # smallest angle π/6
struct M225 end                    # smallest angle π/8

function prototile(name::String)
    name == "m30" && return M30()
    name == "m225" && return M225()
    throw(ArgumentError("expected m30 or m225, got $name"))
end

angles(::M30) = (3, 2, 1)         # in units of π/6
angles(::M225) = (4, 3, 1)        # in units of π/8
max_degree(::M30) = 8
max_degree(::M225) = 10
full_start(::M30, q, side) = q < 7 || side == 2
full_start(::M225, q, side) = q <= 4 || side == 3

struct Term
    coefficient::Int
    column::Int
end

mutable struct MatrixWriter
    io::IO
    rows::Int
    columns::Int
    tiles::Int
end

new_variable!(writer::MatrixWriter) = (writer.columns += 1)
function tile_mass_bound!(writer::MatrixWriter, columns)
    @assert first(columns) == 1 && last(columns) == length(columns)
    writer.tiles = length(columns)
end
function equality!(writer::MatrixWriter, terms)
    writer.rows += 1
    for term in terms
        write(writer.io, htol(Int32(writer.rows)), htol(Int32(term.column)),
              htol(Int32(term.coefficient)))
    end
end

# HiGHS is needed only by search(). Both backends use the same one-based
# variable labels and receive exactly the same equalities in the same order.
struct SolverBackend{T}
    optimizer::T
end
function new_variable!(backend::SolverBackend)
    moi = HiGHS.MOI
    v, _ = moi.add_constrained_variable(backend.optimizer, moi.GreaterThan(0.0))
    return v.value
end
function affine_function(terms)
    moi = HiGHS.MOI
    coeffs = [moi.ScalarAffineTerm(Float64(t.coefficient), moi.VariableIndex(t.column)) for t in terms]
    return moi.ScalarAffineFunction(coeffs, 0.0)
end
function equality!(backend::SolverBackend, terms)
    moi = HiGHS.MOI
    moi.add_constraint(backend.optimizer, affine_function(terms), moi.EqualTo(0.0))
end
function tile_mass_bound!(backend::SolverBackend, tiles)
    moi = HiGHS.MOI
    moi.add_constraint(backend.optimizer, affine_function([Term(1, j) for j in tiles]), moi.LessThan(1.0))
end

# Enumerate angle multisets at vertices and the admissible profiles of a tile.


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



function make_stars(shape)
    stars=Vector{Vector{Site}}()
    largest, middle, _ = angles(shape)
    half_turn = 2largest
    for q in 3:max_degree(shape),t in 0:1,r in 0:q-t,p in 0:q-t-r
        a=q-t-r-p
        largest*r + middle*p + a + half_turn*t == 2half_turn || continue
        s=Site[]
        for (role,n) in enumerate((r,p,a,t))
            append!(s,fill((q,t,role),n))
        end
        push!(stars,s)
    end
    stars
end

function make_profiles(::M30, stars)
    sites=sort!(unique(vcat(stars...)))
    tips(j)=[(q,t) for (q,t,role) in sites if role==j]
    words=CutWord[()]
    append!(words,[(q,) for q in 3:7])
    append!(words,[(q,z) for q in 3:7 for z in q:7 if q+z<=10])
    w(word)=sum(x->x-2,word;init=0)
    profiles=Profile[]
    for r in tips(1),p in tips(2),a in tips(3)
        rem=17-r[1]-p[1]-a[1]
        rem>=0 || continue
        so=(r[2]==0||p[2]==0)
        lo=(r[2]==0||a[2]==0)
        ho=(p[2]==0||a[2]==0)
        for s in words, l in words, h in words
            length(s)<=1 || continue
            so && !isempty(s) && continue
            lo && !isempty(l) && continue
            ho && length(h)>1 && continue
            w(s)+w(l)+w(h)==rem || continue
            for hs in (isempty(s) ? (r[2]==p[2]==0 ? (true,) : (false,true)) : (false,)),
                hl in (isempty(l) ? (lo ? (true,) : (false,true)) : (false,))
                push!(profiles,Profile((r,p,a),(s,l,h),hs,hl))
            end
        end
    end
    profiles,sites
end

function make_profiles(::M225, stars)
    sites=sort!(unique(vcat(stars...)))
    tips(j)=[(q,t) for (q,t,role) in sites if role==j]
    words=CutWord[()]
    for n in 1:3, cs in Iterators.product(ntuple(_->3:7,n)...)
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
                length(s)<=1 || continue
                !isempty(s) && min(r[2],p[2])==0 && continue
                length(l)>1+r[2]+a[2] && continue
                !isempty(h) && min(p[2],a[2])==0 && continue
                for hs in (isempty(s) ? (r[2]==p[2]==0 ? (true,) : (false,true)) : (false,)),
                    hl in (isempty(l) ? (r[2]==0 || a[2]==0 ? (true,) : (false,true)) : (false,))
                    push!(profiles,Profile((r,p,a),(s,l,h),hs,hl))
                end
            end
        end
    end
    profiles,sites
end

# Match whole original edges by endpoint labels and the corner roles at their ends.

function bond!(m,profiles,vars,stars,side,r1,r2)
    groups=Dict{PairKey,Vector{Int}}()
    for (p,x) in zip(profiles,vars)
        whole=side==1 ? p.whole_s : side==2 ? p.whole_l : isempty(p.cuts[3])
        whole || continue
        push!(get!(groups,(p.tips[r1],p.tips[r2]),Int[]), x)
    end
    can_pair(t,i,j)=any(s -> count(==((t...,i)),s)>=1+(i==j) && (t...,j) in s,stars)
    small=Set((isless(b,a) ? (b,a) : (a,b)) for (a,b) in keys(groups))
    for (a,b) in sort!(collect(small))
        forward=get(groups,(a,b),Int[])
        back=get(groups,(b,a),Int[])
        ss=can_pair(a,r1,r1)&&can_pair(b,r2,r2)
        ss_rev=can_pair(b,r1,r1)&&can_pair(a,r2,r2)
        swap=can_pair(a,r1,r2)&&can_pair(b,r1,r2)
        first=[Term(1,x) for x in forward]
        second=[Term(1,x) for x in back]
        if ss
            x = new_variable!(m)
            push!(first,Term(-2,x))
        end
        if a!=b && ss_rev
            x = new_variable!(m)
            push!(second,Term(-2,x))
        end
        if swap
            x = new_variable!(m)
            push!(first,Term(a==b ? -2 : -1,x))
            a==b || push!(second,Term(-1,x))
        end
        equality!(m,first)
        a==b || equality!(m,second)
    end
end

const PPort=NTuple{3,Int}
const Germ=Tuple{Int,Tip,Tip,CutWord,CutWord,Bool,Bool}


const IState=Tuple{Int,PPort,Int,Int}
const TState=Tuple{Int,Int,PPort,Int,Int,Int}
const IStep=Tuple{IState,IState,Germ}
const TStep=Tuple{TState,TState,Germ,Int}


const INCIDENT=((1,2),(1,3),(2,3))
const SIDEROLES=((1,2),(1,3),(2,3))
const CROSSING=((1,2),(2,1),(1,3),(3,1),(2,3),(3,2))


farrole(s,r)=sum(SIDEROLES[s])-r
mateport(p)=p[1]<=3 ? p : (iseven(p[1]) ? p[1]+1 : p[1]-1,p[2],p[3])


phasechange(::M30, p) = 4 <= p[1] <= 5 || p[1] >= 8
phasechange(::M225, p) = p[1] >= 6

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

first_from(cs,s,r) = r == SIDEROLES[s][1] ? first(cs) : last(cs)

function ports(::M30, g,j,isord)
    s=INCIDENT[g[1]][j]
    tip,cut,whole=g[1+j],g[3+j],g[5+j]
    whole && return [(s,tip...)]
    if isord
        s==1 && isempty(cut) && tip[2]==1 && return [(6,tip...)]
        s==3 && length(cut)==1 && return [(7,only(cut),1)]
        return PPort[]
    end
    isempty(cut) && tip[2]==1 && return [(typecode(s,k),tip...) for k in (s+1):3]
    length(cut)==1 && return [(typecode(s,k),only(cut),1) for k in 1:(s-1)]
    PPort[]
end

function ports(::M225, g,j,isord)
    s=INCIDENT[g[1]][j]
    tip,cut,whole=g[1+j],g[3+j],g[5+j]
    whole && return [(s,tip...)]
    out=PPort[]
    for k in 1:3
        k==s && continue
        isord && max(k,s)==3 && continue
        if k>s
            isempty(cut) && tip[2]==1 && push!(out,(typecode(s,k),tip...))
        elseif !isempty(cut)
            enough_room(s,k,length(cut)-1) || continue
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

flat_type(::M30) = Tuple{Int,Tip,Tip,Int}
flat_type(::M225) = Tuple{Int,Tip,Tip,CutWord,Int}
function flat_key(::M30, i, p, a, b, cs, j)
    return (i, p.tips[a], p.tips[b], length(cs) == 2 ? cs[3-j] : 0)
end
flat_key(::M225, i, p, a, b, cs, j) = (i, p.tips[a], p.tips[b], cs, j)

function flatgroups(shape, ps,x,q)
    groups=Dict{flat_type(shape),Vector{Term}}()
    for (p,v) in zip(ps,x), (i,cs) in enumerate(p.cuts), (j,k) in enumerate(cs)
        q==k || continue
        a,b=SIDEROLES[i]
        f = flat_key(shape, i, p, a, b, cs, j)
        push!(get!(groups,f,Term[]),Term(1,v))
    end
    groups
end

# Directed contact records: reversing a segment exchanges its endpoints.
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


function external!(::M30, flux,v,q,f,md,r,i)
    kind,cap1,cap2,extra=f
    side=tangent_type(md)
    k=relation(md)
    cap=i==1 ? cap1 : cap2
    next=k==3 ? sitecode(extra,1) : sitecode(cap...)
    addseam!(flux,v,sitecode(q,1),next,
        kind,4,k==3 ? 4 : SIDEROLES[kind][i],side,r,k==1 ? 4 : farrole(side,r))
end

function external!(::M225, flux,v,q,f,md,r,i)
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

function longfield!(flux,v,mode,side,r,cap,othercap,mark,extra,neighbour,sgn)
    key=(10,mode,side,r,sitecode(cap...),sitecode(othercap...),mark,extra,neighbour)
    field!(flux,v,key,sgn)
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

function ginside!(::M30, flux,v,q,t,g,p)
    p[1]>3 || return
    side,other=CROSSING[p[1]-3]
    if side<other
        shortfield!(flux,v,q,t,g,side,other,0,1)
    else
        j=findfirst(==(side),INCIDENT[g[1]])
        far=g[1+j]
        longfield!(flux,v,2,side,g[1],(q,t),far,p[2],0,other,-1)
    end
end

function ginside!(::M225, flux,v,q,t,g,p)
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

function goutside!(::M30, flux,v,q,f,md,g,i)
    kind,c1,c2,extra=f
    side=tangent_type(md)
    k=relation(md)
    cap,ocap=i==1 ? (c1,c2) : (c2,c1)
    j=findfirst(==(side),INCIDENT[g[1]])
    if k<=2
        longfield!(flux,v,k,kind,SIDEROLES[kind][i],cap,ocap,q,extra,side,1)
    end
    if k==1
        ownerword=g[j+3]
        other=length(ownerword)==2 ? sum(ownerword)-cap[1] : 0
        longfield!(flux,v,1,side,g[1],(q,1),g[j+1],cap[1],other,kind,-1)
    elseif k==2
        shortfield!(flux,v,q,1,g,side,kind,1,0)
    else
        shortfield!(flux,v,q,1,g,side,kind,1,1)
        a,b=sitecode(c1...),sitecode(c2...)
        r1,r2=g[1],farrole(side,g[1])
        if i==2
            field!(flux,v,(12,kind,a,b,q,extra,side,r1,r2),1)
        else
            field!(flux,v,(12,kind,a,b,extra,q,side,r2,r1),-1)
        end
    end
end

function goutside!(::M225, flux,v,q,f,md,g,i)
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

function germports(shape, groups,isord)
    neigh=Dict{PPort,Vector{Tuple{PPort,Germ}}}()
    incoming=Dict{PPort,Vector{Tuple{Germ,Int}}}()
    outgoing=Tuple{PPort,Germ,Int}[]
    for g in sort!(collect(keys(groups))), j in 1:2
        us=ports(shape, g,j,isord)
        vs=ports(shape, g,3-j,isord)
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

# Full-vertex angle fans: enumerate forward, then prune paths backward from the closing state.

function ordflow!(shape, m,ps,x,q,flux)
    ANG = angles(shape)
    full_turn = 4first(ANG)
    groups=germgroups(ps,x,q,0)
    neigh,_,_=germports(shape, groups,true)
    arc=0
    for root in sort!([p for p in keys(neigh) if full_start(shape, q, p[1])])
        side=root[1]<=3 ? root[1] : CROSSING[root[1]-3][2]
        for r0 in SIDEROLES[side], b0 in (root[1]<=3 ? (0:2) : (0:0))
            v0=(0,root,r0,b0)
            vend=(full_turn,root,r0,b0)
            prev=Set{IState}([v0])
            steps=Vector{IStep}[]
            for i in 1:q
                here=IStep[]
                next=Set{IState}()
                for u in prev, (e,g) in get(neigh,u[2],Tuple{PPort,Germ}[])
                    a=u[1]+ANG[g[1]]
                    a+q-i <= full_turn <= a+first(ANG)*(q-i) || continue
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
                    z=new_variable!(m)
                    internal!(flux,z,q,0,u[2],u[3],g[1])
                    seedpair!(flux,z,q,0,u[2],u[3],u[4],g[1],seedlabel(g,u[2],q))
                    ginside!(shape, flux,z,q,0,g,u[2])
                    ginside!(shape, flux,z,q,0,g,mateport(v[2]))
                    push!(groups[g],Term(-1,z))
                    i>1 && push!(before[u],Term(-1,z))
                    i<q && push!(get!(after,v,Term[]),Term(1,z))
                    arc+=1
                end
                for ts in values(before)
                    equality!(m,ts)
                end
                before=after
            end
        end
    end
    for ts in values(groups)
        equality!(m,ts)
    end
    println("ordinary q=",q," germs=",length(groups)," arcs=",arc)
end

function tangent(g,j,cap,other)
    g[5+j] && return Int[]
    tip,cut=g[1+j],g[3+j]
    side=INCIDENT[g[1]][j]
    !isempty(cut) && return cap[2]==1 && cap[1] in cut ? [3side-2] : Int[]
    out=Int[]
    tip==cap && push!(out,3side-1)
    tip==(other,1) && push!(out,3side)
    out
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

const LENGTH_M30 = ((1,0),(0,1),(2,0))
const LENGTH_M225 = ((1,0,0),(0,1,0),(0,0,1))

function positive_pair(a,b)
    a==0 && return b>0
    (b==0 || sign(a)==sign(b)) && return a>0
    sign(a)*sign(a*a-3b*b)>0
end

function sign_quad(a,b)
    a==0 && return sign(b)
    (b==0 || sign(a)==sign(b)) && return sign(a)
    sign(a)*sign(a*a-2b*b)
end

function positive_length(a,b,c)
    x,y=a+b,b
    q=sign_quad(x,y)
    q==0 && return c>0
    (c==0 || q==sign(c)) && return q>0
    q*sign_quad(x*x+2y*y-4c*c,2x*y-2c*c)>0
end

enough_room(s,k,n)=positive_length((LENGTH_M225[s].-LENGTH_M225[k].-(n,0,0))...)

function span(md)
    n=relation(md)
    u=LENGTH_M30[tangent_type(md)]
    n==1 && return ((0,0),u,false,false)
    n==2 && return (u,u,true,false)
    (u,(2,0),false,true)
end

function span(md,nmarks)
    t=relation(md)
    u=LENGTH_M225[tangent_type(md)]
    t==1 && return ((0,0,0),u,false)
    t==2 && return (u,u,true)
    (u.+(nmarks-1,0,0),(0,0,1),false)
end

function fits(::M30, kind,l,r,k,extra)
    l0,l1,lf,lp=span(l)
    r0,r1,rf,rp=span(r)
    (lp+rp)==(extra>0) || return false
    f=LENGTH_M30[kind]
    low=f.-l0.-r0
    high=l1.+r1.-f
    lf&&rf && return low==(0,0)
    positive_pair(low...) && positive_pair(high...)
end

function fits(::M225, kind,l,r,nl,nr)
    l0,l1,lf=span(l,nl)
    r0,r1,rf=span(r,nr)
    f=LENGTH_M225[kind]
    low=f.-l0.-r0
    high=l1.+r1.-f
    lf&&rf && return low==(0,0,0)
    positive_length(low...) && positive_length(high...)
end

function tangent_at(::M30, g, j, f, i)
    return tangent(g, j, f[1+i], f[4])
end
function tangent_at(::M225, g, j, f, i)
    cs, idx = f[4], f[5]
    marks = i == 1 ? idx-1 : length(cs)-idx
    adjacent = marks == 0 ? 0 : cs[idx + (i == 1 ? -1 : 1)]
    return tangent(g, j, f[1+i], marks, adjacent, length(cs))
end
fits_flat(shape::M30, f, left, right) = fits(shape, f[1], left, right, 0, f[4])
fits_flat(shape::M225, f, left, right) = fits(shape, f[1], left, right, f[5]-1, length(f[4])-f[5])

# Half-vertex fans: paths terminate at the two sides of the same straight-angle edge.

function trueflow!(shape, m,ps,x,q,flux)
    ANG = angles(shape)
    half_turn = 2first(ANG)
    groups=germgroups(ps,x,q,1)
    flats=flatgroups(shape, ps,x,q)
    neigh,inc,out=germports(shape, groups,false)
    root=(0,0,(0,0,0),0,0,0)
    leaf=(half_turn,0,(0,0,0),0,0,0)
    n=q-1
    arc=0
    for f in sort!(collect(keys(flats)))
        prev=Set{TState}()
        init=TStep[]
        for (p,g,j) in out, md in tangent_at(shape, g, j, f, 1)
            w=(ANG[g[1]],md,p,phasechange(shape, p) ? 1 : 0,g[1],seedlabel(g,mateport(p),q))
            push!(init,(root,w,g,md))
            push!(prev,w)
        end
        steps=[init]
        for i in 2:n-1
            here=TStep[]
            next=Set{TState}()
            for u in prev, (p,g) in get(neigh,u[3],Tuple{PPort,Germ}[])
                k=u[4]+phasechange(shape, p)
                k<=1 || continue
                a=u[1]+ANG[g[1]]
                a+n-i <= half_turn <= a+first(ANG)*(n-i) || continue
                w=(a,u[2],p,k,g[1],seedlabel(g,mateport(p),q))
                push!(here,(u,w,g,0))
                push!(next,w)
            end
            push!(steps,here)
            prev=next
        end
        last=TStep[]
        for p in prev, (g,j) in get(inc,p[3],Tuple{Germ,Int}[])
            p[1]+ANG[g[1]]==half_turn || continue
            for md in tangent_at(shape, g, j, f, 2)
                fits_flat(shape, f, p[2], md) || continue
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
                z=new_variable!(m)
                push!(groups[g],Term(-1,z))
                if i==1
                    push!(flats[f],Term(-1,z))
                    external!(shape, flux,z,q,f,md,g[1],1)
                    goutside!(shape, flux,z,q,f,md,g,1)
                else
                    push!(before[u],Term(-1,z))
                    internal!(flux,z,q,1,u[3],u[5],g[1])
                    seedpair!(flux,z,q,1,u[3],u[5],u[6],g[1],seedlabel(g,u[3],q))
                    ginside!(shape, flux,z,q,1,g,u[3])
                end
                if i==n
                    external!(shape, flux,z,q,f,md,g[1],2)
                    goutside!(shape, flux,z,q,f,md,g,2)
                else
                    ginside!(shape, flux,z,q,1,g,mateport(v[3]))
                end
                i<n && push!(get!(after,v,Term[]),Term(1,z))
                arc+=1
            end
            for ts in values(before)
                equality!(m,ts)
            end
            before=after
        end
    end
    for ts in Iterators.flatten((values(groups),values(flats)))
        equality!(m,ts)
    end
    println("true q=",q," germs=",length(groups)," flats=",length(flats)," arcs=",arc)
end

function build_model!(m, shape)
    stars = make_stars(shape)
    ps, sites = make_profiles(shape, stars)
    x = [new_variable!(m) for _ in ps]
    y = [new_variable!(m) for _ in stars]
    tile_mass_bound!(m, x)
    actual(p,d) = sum(c -> count(==(d),c), p.cuts)
    for (q,t,r) in sites
        terms = Term[]
        for (p,col) in zip(ps, x)
            incidences = r == 4 ? actual(p,q) : Int(p.tips[r] == (q,t))
            iszero(incidences) || push!(terms, Term(incidences,col))
        end
        for (star,col) in zip(stars, y)
            multiplicity = Base.count(==((q,t,r)), star)
            iszero(multiplicity) || push!(terms, Term(-multiplicity,col))
        end
        equality!(m, terms)
    end
    for (side,j,k) in ((1,1,2),(2,1,3),(3,2,3))
        bond!(m,ps,x,stars,side,j,k)
    end
    flux = Dict{Tuple,Vector{Term}}()
    for q in 4:max_degree(shape)
        ordflow!(shape,m,ps,x,q,flux)
    end
    for q in 3:7
        trueflow!(shape,m,ps,x,q,flux)
    end
    for terms in values(flux)
        equality!(m,terms)
    end
    println("transport rows=",length(flux))
    return x
end

# Tables 11 and 12 use the relaxed long-leg rule for π/8, including the 44
# records with a single long-leg subdivision and two full endpoints.
function table11()
    for (name, star_count, expected, extra) in (
        ("m30", 20, [147,206,343,410,437,294,122], [0,0,0,0,0,0,0]),
        ("m225", 18, [184,180,208,366,438,480,235], [0,22,13,7,2,0,0]))
        shape = prototile(name)
        stars = make_stars(shape)
        profiles, _ = make_profiles(shape, stars)
        cost(p) = 17 - sum(first, p.tips)
        redundant(p) = p.tips[1][2] == p.tips[3][2] == 0 && !isempty(p.cuts[2])
        counts = [count(p -> cost(p) == k, profiles) for k in 0:6]
        excess = [count(p -> cost(p) == k && redundant(p), profiles) for k in 0:6]
        length(stars) == star_count && counts == expected && excess == extra ||
            error("Table 11 mismatch for $name")
        println(name, ": stars=", length(stars), ", tile profiles=", length(profiles),
                ", counts=", counts, ", redundant long-leg records=", excess)
    end
end

"""Regenerate prefix.raw (little-endian signed 32-bit triples) and prefix.shape."""
function generate(name::String, prefix::String)
    shape = prototile(name)
    directory = dirname(abspath(prefix))
    mkpath(directory)
    mktempdir(directory) do temp
        raw = joinpath(temp, "matrix.raw")
        dimensions = open(raw, "w") do io
            writer = MatrixWriter(io, 0, 0, 0)
            tiles = build_model!(writer, shape)
            @assert length(tiles) == writer.tiles
            return (writer.rows, writer.columns, writer.tiles)
        end
        shape_file = joinpath(temp, "matrix.shape")
        open(shape_file, "w") do io
            println(io, join(dimensions, " "))
        end
        mv(raw, prefix * ".raw"; force=true)
        mv(shape_file, prefix * ".shape"; force=true)
        println(name, ": ", dimensions[1], " rows, ", dimensions[2], " columns, ",
                dimensions[3], " tile profiles")
        return dimensions
    end
end

"""Use HiGHS to propose a dual; accept only a strict, exact integer bound."""
function search(name::String)
    shape = prototile(name)
    if !isdefined(@__MODULE__, :HiGHS)
        Base.find_package("HiGHS") === nothing &&
            error("The optional search command requires the Julia package HiGHS.")
        @eval import HiGHS
    end
    return Base.invokelatest(search_loaded, shape)
end

function search_loaded(shape)
    moi = HiGHS.MOI
    model = HiGHS.Optimizer()
    moi.set(model, moi.Silent(), true)
    moi.set(model, moi.RawOptimizerAttribute("threads"), 1)
    moi.set(model, moi.RawOptimizerAttribute("solver"), "ipm")
    moi.set(model, moi.RawOptimizerAttribute("run_crossover"), "off")
    moi.set(model, moi.RawOptimizerAttribute("time_limit"), shape isa M30 ? 95.0 : 110.0)
    tiles = build_model!(SolverBackend(model), shape)
    objective = affine_function([Term(-1, j) for j in tiles])
    moi.set(model, moi.ObjectiveFunction{typeof(objective)}(), objective)
    moi.set(model, moi.ObjectiveSense(), moi.MIN_SENSE)
    moi.optimize!(model)
    status = moi.get(model, moi.TerminationStatus())
    status == moi.OPTIMAL || error("HiGHS did not supply an optimal dual: $status")

    # Recompute the dual-weighted columns over the integers. Each nonnegative
    # variable is at most 3 when tile mass is one (see the counting bounds).
    denominator = big(10)^10
    residual = zeros(BigInt, moi.get(model, moi.NumberOfVariables()))
    residual[tiles] .= -denominator
    dual_value = big(0)
    used = 0
    for (F, S) in moi.get(model, moi.ListOfConstraintTypesPresent())
        F <: moi.ScalarAffineFunction || continue
        for index in moi.get(model, moi.ListOfConstraintIndices{F,S}())
            y = round(BigInt, moi.get(model, moi.ConstraintDual(), index) * Float64(denominator))
            iszero(y) && continue
            fn = moi.get(model, moi.ConstraintFunction(), index)
            limit = moi.get(model, moi.ConstraintSet(), index)
            if limit isa moi.LessThan
                y <= 0 || error("invalid dual sign for tile-mass bound")
                rhs = limit.upper
            elseif limit isa moi.EqualTo
                rhs = limit.value
            else
                error("unexpected constraint set in the geometric model")
            end
            dual_value += BigInt(rhs - fn.constant) * y
            for a in fn.terms
                residual[a.variable.value] -= BigInt(a.coefficient) * y
            end
            used += 1
        end
    end
    loss = 3 * sum(r -> max(0, -r), residual)
    bound = (dual_value - loss) // denominator
    println("Exact lower bound on negative tile mass: ", bound, "; nonzero dual rows: ", used)
    bound > -1 || error("The exact dual bound does not exclude unit tile mass")
    return bound
end
end # module TerminalGeometry

module TerminalCertificates

using SHA
using ..AppendixData: data_root, read_json, scratch_parent
using ..TerminalGeometry

# The four endpoints are the cumulative row counts in the order of Section 7.3.
const group_ends = Dict("m30" => [28, 234, 102839, 106722],
                       "m225" => [36, 285, 70812, 74925])
const models = ("m30", "m225")

function read_witness(folder, model, dimensions)
    w = read_json(joinpath(folder, "first_three", model * ".json"))
    rows, columns, tiles = dimensions
    ends = group_ends[model]
    w["dimensions"] == dimensions && w["index_base"] == 1 &&
        w["group_end_rows"] == ends && last(ends) == rows || error("Witness indexing mismatch")
    denominator = w["denominator"]
    denominator isa Integer && denominator > 0 || error("Invalid witness denominator")
    numerators = Dict{Int,BigInt}()
    for entry in w["entries"]
        length(entry) == 2 || error("Invalid witness entry")
        j, k = entry
        j isa Integer && 1 <= j <= columns && k isa Integer && k > 0 || error("Invalid coordinate")
        haskey(numerators, j) && error("Duplicate witness at column $j")
        numerators[j] = k
    end
    sum(k for (j,k) in numerators if j <= tiles) == denominator || error("Tile mass differs from one")
    total = sum(values(numerators))
    total == w["total_numerator"] && total <= 7 * big(denominator) || error("Invalid total mass")
    return (; numerators, denominator, total, expected=w["fourth_group_nonzero_residuals"])
end

"""Apply both certificates in one pass over the little-endian (row, column, value) triples."""
function apply_certificates(raw, weights, scores, witness, residual)
    digest = SHA.SHA2_256_CTX()
    buffer = Vector{UInt8}(undef, 12 * 65536)
    open(raw, "r") do input
        while !eof(input)
            n = readbytes!(input, buffer)
            n % 12 == 0 || error("Partial coefficient triple in $raw")
            SHA.update!(digest, buffer, n)
            words = reinterpret(Int32, @view buffer[1:n])
            for k in 1:3:length(words)
                i, j, a = ltoh(words[k]), ltoh(words[k+1]), ltoh(words[k+2])
                1 <= i <= length(weights) && 1 <= j <= length(scores) || error("Invalid matrix index")
                scores[j] += a * weights[i]
                coefficient = get(witness.numerators, j, nothing)
                if !isnothing(coefficient)
                    residual[i] += a * coefficient
                end
            end
        end
    end
    return bytes2hex(SHA.digest!(digest))
end

function verify(model, folder, matrix_dir, record)
    prefix = joinpath(matrix_dir, model)
    dimensions = parse.(Int, split(read(prefix * ".shape", String)))
    dimensions == record["dimensions"] || error("Matrix shape mismatch for $model")
    rows, columns, tiles = dimensions
    weights_bytes = read(joinpath(folder, model * ".weights"))
    bytes2hex(sha256(weights_bytes)) == record["weights_sha256"] || error("Weight checksum mismatch")
    weights = parse.(BigInt, split(String(weights_bytes)))
    length(weights) == rows || error("Unexpected number of row weights")
    witness = read_witness(folder, model, dimensions)

    scale = BigInt(record["scale"])
    scores = zeros(BigInt, columns)
    scores[1:tiles] .= scale
    residual = zeros(BigInt, rows)
    digest = apply_certificates(prefix * ".raw", weights, scores, witness, residual)
    digest == record["matrix_sha256"] || error("Matrix checksum mismatch for $model")
    histogram = [count(<=(0), scores), count(==(1), scores), count(==(2), scores)]
    highest = maximum(scores)
    histogram == record["column_histogram_le_zero_one_two"] || error("Column distribution mismatch")
    highest == record["maximum"] && scale > 7 * highest || error("Dual bound does not give exclusion")
    ends = group_ends[model]
    starts = [1; ends[1:3] .+ 1]
    failures = [count(!iszero, view(residual, a:b)) for (a,b) in zip(starts, ends)]
    failures[1:3] == [0, 0, 0] || error("A witness fails one of the first three groups")
    failures[4] == witness.expected && failures[4] > 0 || error("Fourth-group residual mismatch")
    println("$model: $rows rows, $columns columns, $tiles tile types; ",
            "scores (nonpositive, 1, 2) = $histogram, max = $highest, D - 7H = $(scale - 7 * highest)")
    println("  $(length(witness.numerators)) witness entries, tile mass 1, ",
            "total mass $(witness.total)/$(witness.denominator), nonzero residuals $failures")
end

function verify_both(matrix_dir=joinpath(data_root(), "terminal"))
    folder = joinpath(data_root(), "terminal")
    records = read_json(joinpath(folder, "certificate.json"))
    for model in models
        verify(model, folder, matrix_dir, records[model])
    end
end

function rebuild(destination=nothing)
    mktempdir(scratch_parent()) do staging
        for model in models
            TerminalGeometry.generate(model, joinpath(staging, model))
        end
        verify_both(staging)
        if !isnothing(destination)
            mkpath(destination)
            names = readdir(staging)
            for name in names
                target = joinpath(destination, name)
                if ispath(target)
                    isfile(target) && open(sha256, target) == open(sha256, joinpath(staging, name)) ||
                        error("An existing file differs from the regenerated matrix: $target")
                end
            end
            for name in names
                target = joinpath(destination, name)
                ispath(target) || cp(joinpath(staging, name), target)
            end
            println("Verified matrices in ", abspath(destination))
        end
    end
end

const help = """
Usage: julia terminal_triangles.jl COMMAND [ARGUMENT]
  all                 Enumerate Table 11 and verify Table 12 and both appendix witnesses.
  table11             Enumerate the initial tile types.
  verify [DIRECTORY]  Check archived or regenerated matrices against the published certificates.
  rebuild [DIRECTORY] Regenerate both matrices from the geometry, verify them, and optionally save them.
  search m30|m225     Search for dual weights with the optional HiGHS.jl package.
"""

function main(args)
    command = isempty(args) ? "all" : first(args)
    rest = isempty(args) ? String[] : args[2:end]
    if command in ("-h", "--help", "help") && isempty(rest)
        print(help)
    elseif command == "all" && isempty(rest)
        TerminalGeometry.table11()
        verify_both()
    elseif command == "table11" && isempty(rest)
        TerminalGeometry.table11()
    elseif command == "verify" && length(rest) <= 1
        verify_both(rest...)
    elseif command == "rebuild" && length(rest) <= 1
        rebuild(rest...)
    elseif command == "search" && length(rest) == 1 && only(rest) in models
        TerminalGeometry.search(only(rest))
    else
        throw(ArgumentError(help))
    end
end
end

if abspath(PROGRAM_FILE) == @__FILE__
    TerminalCertificates.main(ARGS)
end
