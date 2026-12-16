"""[CERTIFIED] Test within-budget projections using independent perturbed cuts."""
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys
from paths import read_edges, require, templates
from prices import (ALL, PENCIL, DEN, BASE, cell, row_data, choices, assignments, profiles)
CASES = templates()
TOL = DEN//40


def singletons():
    """Singleton blocks. Cover by disjoint conflicts, also after fixing sum bits."""
    def reverse(x):
        return int(f"{x:012b}"[::-1],2)

    def bound(a,b,h=0,fixed=()):
        # A cell is specified by its sum and difference. Bucket black
        # candidates along both diagonals and match opposite colours.
        white, black = [],set()
        ss,dd = [[] for _ in range(24)],[[] for _ in range(24)]
        pins = dict(fixed)
        for i in range(12):
            w = (a>>i)&1
            for j in range(12):
                s,d = i+j+h,12+i-j
                if ((b>>j)&1)!=w or pins.get(s,w)!=w:
                    continue
                if w:
                    white.append((s,d))
                else:
                    black.add((s,d))
                    ss[s].append((s,d))
                    dd[d].append((s,d))
        pairs = {}
        def grow(u,seen):
            s,d = u
            for v in ss[s]+dd[d]:
                if v not in seen:
                    seen.add(v)
                    if v not in pairs or grow(pairs[v],seen):
                        pairs[v] = u
                        return True
            return False
        for u in white:
            grow(u,set())
        require(len(set(pairs.values()))==len(pairs))
        require(all(v in black and u in white and (v[0]==u[0] or v[1]==u[1])
                    for v,u in pairs.items()))
        return len(white)+len(black)-len(pairs)

    roles = [(63,r) for r in (231,399,455,483,903)]+[(175,1365)]

    six = [x for x in range(4096) if x.bit_count()==6 and x<=reverse(x)]
    require(len(six)==472)
    possible = [(a,b) for a,b in combinations_with_replacement(six,2) if bound(a,b)>=42]
    require(possible==roles)
    checks = 0
    for (a,b),r,c,h in product(roles,range(2),range(2),range(2)):
        row,col = reverse(a) if r else a,reverse(b) if c else b
        require(bound(row,col,h)==42)
        # Force a wrong answer on either axis. A wrong majority pins
        # two of the three votes. The difference carry just shifts all
        # differences equally, and transposition preserves the sums.
        if a==63:
            bad = [((6,r),)] + list(combinations([(8,c),(9,c),(14,1-c)],2))
        else:
            t = c^h
            bad = list(combinations([(9,r),(10,r),(13,1-r)],2))
            bad += list(combinations([(9,1-t),(10,t),(13,t)],2))
        for pins in bad:
            require(bound(row,col,h,pins)<42)
            checks += 1
    require(checks==208)
    print('[CERTIFIED] singleton pairs',len(six)*(len(six)+1)//2,'wrong-sign cases',checks)


def geometry(cases):
    # Build rectangles in spatial order first. The C++ verifier uses
    # increasing population in the test frame for the order of columns.
    rects = set()
    local = set()
    for left,right,top,bottom in product(cases, repeat=4):
        coords = {}
        for i,j in product(range(2), repeat=2):
            v = (left,right)[j]
            u = (top,bottom)[i]
            if v[i] != (u[j]^1):
                break
            coords[i,j] = (v[i],v[2+2*i],2-v[3+2*i],u[2+2*j],2-u[3+2*j])
        else:
            for g in range(2):
                obs = tuple((i,j,g,*coords[i,j^g]) for i,j in product(range(2),repeat=2))
                rects.add(obs)
                local.update(obs)
    require(len(rects) == 592 and len(local) == 144)
    return rects


def flow(n, edges):
    source, sink = n, n+1
    graph = [{} for _ in range(n+2)]
    for x,y,p in edges:
        assert x != y and p >= 0
        graph[x][y] = graph[x].get(y,0)+p
        graph[y].setdefault(x,0)
    value = 0
    while True:
        parent = {source: source}
        queue = [source]
        for x in queue:
            for y,cap in graph[x].items():
                if cap and y not in parent:
                    parent[y] = x
                    queue.append(y)
            if sink in parent:
                break
        if sink not in parent:
            assert value == sum(c for x,y,c in edges if x in parent and y not in parent)
            return value, set(parent)
        x = sink
        path = []
        while x != source:
            path.append((parent[x],x))
            x = parent[x]
        pushed = min(graph[x][y] for x,y in path)
        value += pushed
        for x,y in path:
            graph[x][y] -= pushed
            graph[y][x] += pushed


def prices():
    old = profiles(Path("profiles.txt").read_text())
    specific = assignments(Path("pairs.txt").read_text(),old)
    require(DEN==60*BASE)
    bank = [(m,tuple(tuple(60*v for v in z) for z in y)) for m,y in old]
    rows,index = row_data(Path("rows.txt").read_text())
    cfg = choices(Path("defaults.txt").read_text())
    require(set(index)=={k for k,v in cfg.items() if v==0})
    m,y = bank[0]
    ten = m,tuple(tuple(10*v//9 for v in z) for z in y)
    def get(t):
        if t in index:
            return rows[index[t]]
        if t in specific:
            return bank[specific[t]]
        return ten if cfg.get(t)==10 else bank[0]
    return get


def maximize(a,b,p,r,c,x,y,u,v,g,bonus):
    marked = set()
    for reverse_d,(prof,indices) in enumerate(((r,(x,y)),(c,(u,v)))):
        for axis,k in enumerate(indices):
            for j in (prof[0][k],prof[0][k+3]):
                if j>=0:
                    marked.add(j if axis==0 else (47-j if reverse_d else 24+j))
    free = [j for j in range(48) if j not in marked]
    marked = sorted(marked)
    def score(t):
        return cell(a,b,p,r,c,x,y,u,v,g,t&PENCIL,t>>24)+sum(val for i,val in bonus if (t>>i)&1)
    edges = []
    weight = [0]*48
    for i in range(12):
        for j in range(12):
            if ((a>>i)^(b>>j))&1:
                continue
            h,k = i+j+p//2,36+i-j-p%2
            if h in marked or k in marked:
                continue
            for q,t in ((h,k),(k,h)):
                weight[q] += 2*DEN
                edges.append((q,t,2*DEN))
    best = []
    for f in range(1<<len(marked)):
        base = sum(1<<j for i,j in enumerate(marked) if (f>>i)&1)
        flat = score(base)
        links = edges.copy()
        positive = 0
        for i in free:
            value = score(base+(1<<i))-flat+weight[i]
            if value>0:
                positive += value
                links.append((48,i,value))
            elif value<0:
                links.append((i,49,-value))
        cost,cut = flow(48,links)
        word = base+sum(1<<i for i in free if i in cut)
        total = score(word)
        require(total == flat+positive-cost)
        best.append((total,word))
    _,z = max(best)
    projection = ((z>>5)&16383) + 16384*((z>>29)&16383)
    return cell(a,b,p,r,c,x,y,u,v,g,z&PENCIL,z>>24),projection,len(best)


def check(r,c,graph,projected,profile,rects,quick):
    u,v = 6-r[0].bit_count(),r[1].bit_count()-6
    g,h = (1,1) if c[0]==c[1] else (6-c[0].bit_count(),c[1].bit_count()-6)
    seen = {}
    def args(w):
        i,j,e,p,x,y,l,m = w
        a,b = r[i],c[j^e]^(ALL if e else 0)
        return (a,b,p,profile(r),profile(c),x,y,l,m,e)
    def value(w):
        if w not in seen:
            seen[w] = maximize(*args(w),[])
        return seen[w]
    def weight(w):
        return (v,u)[w[0]]*(h,g)[w[1]^w[2]]
    eligible = {}
    if c[0]==c[1]:
        rects = [tuple((i,0,0,k[i],k[2+2*i],2-k[3+2*i],0,0)
                       for i in range(2)) for k in CASES]
    for rect in rects:
        z = sum((value(w)[0]+TOL)*weight(w) for w in rect)
        if z>=0:
            m = len(rect)//2
            for pair in zip(rect[:m],rect[m:],strict=True):
                eligible[pair] = max(z,eligible.get(pair,0))
    mask = additions = shifts = near = 0
    for (a,b),slack in sorted(eligible.items()):
        k = CASES.index((a[3],b[3],a[4],2-a[5],b[4],2-b[5]))
        mask |= 1<<k
        x,y = value(a)[1],value(b)[1]
        require((k,x,y) in projected[r,c])
        for w in (a,b):
            mx,old,_ = value(w)
            budget = slack//weight(w)
            if not budget:
                continue
            for j in range(0,28,9 if quick else 1):
                cost = budget*(1-2*((old>>j)&1))
                t,bit,n = maximize(*args(w),[(5+j+10*(j//14),cost)])
                require(0<=mx-t<=budget)
                require((k,bit if w==a else x,y if w==a else bit) in projected[r,c])
                additions += n
                shifts += bit!=old
                near += t!=mx
    require(mask==graph[r][c] and mask)
    print("[CERTIFIED] masks",*r,*c,"templates",mask,"families",len(eligible),
          "corners",len(seen),"branches",sum(w[2] for w in seen.values()),
          "perturbed",additions,"changes",shifts,"strict losses",near)
    return shifts,near


def main():
    require(__debug__ and sys.argv[1:] in ([],["--fast"]))
    singletons()
    graph = read_edges([Path("active.txt").read_text()])
    profile = prices()
    rects = sorted(geometry(CASES))
    pairs = [((0,251),(31,4063)),((391,487),(63,63)),
             ((15,255),(0,4063)),((3608,3868),(63,63)),
             ((2064,3704),(63,63)),((3120,3704),(3968,191)),
             ((3184,3704),(63,63)),((0,959),(3,4087)),((3968,4064),(3128,3704)), ((3408,3924),(1365,1365))]
    pairs = pairs[:2] if sys.argv[1:] else pairs
    projected = {p:set() for p in pairs}
    for line in Path("projections.log").read_text().splitlines():
        if not line.startswith("P "):
            continue
        a,b,c,d,k,n,m,*w = map(int,line.split()[1:])
        pair = (a,b),(c,d)
        if pair in projected:
            projected[pair].update((k,x,y) for x in w[:n] for y in w[n:])
    count = [check(r,c,graph,projected,profile,rects,bool(sys.argv[1:])) for r,c in pairs]
    require(sum(x for x,y in count)>0)
    if not sys.argv[1:]:
        require(sum(y for x,y in count)>0)


if __name__=="__main__":
    main()
