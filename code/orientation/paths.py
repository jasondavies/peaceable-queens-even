"""[CERTIFIED] Check the joint-pencil potentials, including reflected edges."""
from collections import Counter, defaultdict
from pathlib import Path
import re
import sys

def require(p):
    if not p:
        raise ValueError("invalid active table")


def mixed(a,b):
    return 0<=a<4096 and 0<=b<4096 and a.bit_count()<6<b.bit_count()


def read_edges(blocks):
    graph = defaultdict(dict)
    def add(a,b,c,d,mask):
        require(mixed(a,b) and 0<mask<8192)
        require(graph[a,b].get((c,d),mask)==mask)
        graph[a,b][c,d] = mask
    for block in blocks:
        for line in block.splitlines():
            kind,*data = line.split()
            if kind=="S":
                a,b,c,mask = map(int,data)
                require(0<=c<4096 and c.bit_count()==6 and c<=int(f"{c:012b}"[::-1],2))
                add(a,b,c,c,mask)
            elif kind=="E":
                a,b,c,d,x,y = map(int,data)
                add(a,b,c,d,x)
                add(c,d,a,b,y)
            else:
                require(kind in ("matrix","classes","direct","[CERTIFIED]","profiles","total"))
    return dict(graph)


def templates():
    body = Path(__file__).with_name("check.cpp").read_text().split("constexpr int cases[][6]",1)[1].split("struct Corner",1)[0]
    cases = [tuple(map(int,z.split(","))) for z in re.findall(r"\d+(?:,\d+){5}",body)]
    require(len(set(cases))==len(cases)==13)
    require(cases[1]==(0,0,1,0,0,1) and cases[11]==(3,3,2,1,1,2))
    lean = Path(__file__).resolve().parents[2].joinpath("lean","Orientation.lean")
    body = lean.read_text().split("def cases13",1)[1].split("theorem thirteen",1)[0]
    require(cases == [tuple(map(int,z.split(","))) for z in re.findall(r"\d+(?:,\d+){5}",body)])
    return cases


def requests(graph):
    for r in sorted(set(graph)):
        for c,mask in sorted(graph[r].items()):
            yield (*r,*c,mask)


def parse(lines,graph):
    families = defaultdict(set)
    used = defaultdict(int)
    wanted = {(a,b,c,d):tag for a,b,c,d,tag in requests(graph)}
    for line in lines:
        if line.startswith("profiles "):
            continue
        word,*vals = line.split()
        require(word=="P")
        a,b,c,d,tag,n,m,*cuts = map(int,vals)
        require((a,b,c,d) in wanted and 0<=tag<13)
        require(n>0 and m>0 and n+m==len(cuts) and all(0<=x<1<<28 for x in cuts))
        left,right = cuts[:n],cuts[n:]
        require(left==sorted(set(left)) and right==sorted(set(right)))
        used[a,b,c,d] |= 1<<tag
        families[a,b].add(((c,d),tag,tuple(left),tuple(right)))
    require(used==wanted and set(families)==set(graph))
    return families


def potential(edges,bound=3):
    # The least nonnegative solution. A direct check of every edge
    # after constructing the potential suffices for the upper bound.
    vertices = {a for pair in edges for a in pair}
    require(vertices and all(e in (0,1) for e in edges.values()))
    adj = defaultdict(list)
    for (x,y),e in edges.items():
        adj[y].append((x,e))
    p = dict.fromkeys(vertices,0)
    todo = list(vertices)
    while todo:
        y = todo.pop()
        for x,e in adj[y]:
            if p[x]<p[y]+e:
                p[x] = p[y]+e
                require(p[x]<=bound)
                todo.append(x)
    require(all(p[x]>=p[y]+e for (x,y),e in edges.items()))
    require(all(0<=h<=bound for h in p.values()))
    return p


# Assign one of three references to 35 ordered pairs.
A = (3968,4064)
U = (3408,3924)
EXTRA = (15,255)
NAMED = {A,U,EXTRA,(391,487)} | {
    (x,y) for x in (3120,3128,3184,3632) for y in (3644,3868,3896,3900)}
NAMED |= {(195,487),(199,487),(227,487),(451,487)} | {
    (391,y) for y in (463,911,967,975)} | {
    (3608,y) for y in (3644,3868,3896,3900)} | {
    (x,3704) for x in (3120,3128,3184,3632)}
PARTNER = {63:455,455:63,175:1365,1365:175}


def role(a):
    if a[0]==a[1]:
        return a[0] if a[0] in PARTNER else 0
    if a==A:
        return 63
    if a==U:
        return 175
    if a in NAMED and a!=EXTRA:
        return 455
    return 0


def positive(r,t):
    require((r^t).bit_count()!=6)
    return int((r^t).bit_count()<6)


def maj(x,y,z):
    return int(x+y+z>=2)


def bit_test(r,c,t,u,s,d,p):
    # In this test r is one member of the row pair and c is the
    # opposite block. Check the row at both independent reflections.
    for flip_row in (0,1):
        for flip_col in (0,1):
            swap = flip_row!=flip_col
            def S(i):
                return ((d if swap else s)>>(18-i if flip_row else i-5))&1
            h,l = divmod(p,2)
            if swap:
                h,l = l,h
            h ^= flip_col
            l ^= flip_col
            def test(k):
                if k==63:
                    return S(6)
                if k==455:
                    return maj(S(8),S(9),1-S(14))
                if k==175:
                    return maj(S(9),S(10),1-S(13))
                require(k==1365)
                return maj(1-S(9),S(10),S(13))^h
            if test(t)!=(positive(r,t)^flip_row):
                return False
            if c[0]==c[1] and test(u)!=(positive(c[0],u)^flip_col):
                return False
    return True


def mismatch(r,c):
    # Incompatible roles. Charge an unclassified mixed pair first,
    # delaying EXTRA if the other pair is also unclassified.
    if c[0]==c[1]:
        return 1
    if c!=EXTRA and role(c)==0 and (role(r)!=0 or r==EXTRA):
        return 0
    if c==EXTRA and role(r)!=0:
        return 0
    return 1


def transitions(cases,data,r):
    contact = {}
    tests = 0
    def add(a,b,miss):
        for key in ((a,b),(b[::-1],a[::-1])):
            contact[key] = max(contact.get(key,0),miss)
    t = role(r)
    for c,tag,left,right in data:
        p,q,i,j,k,l = cases[tag]
        u = role(c)
        compatible = t!=0 and u==PARTNER[t]
        def corner(x,y):
            return bit_test(r[y],c,t,u,x%16384,x>>14,(p,q)[y])
        if compatible:
            one = {x:corner(x,0) for x in left}
            two = {y:corner(y,1) for y in right}
            tests += len(one)+len(two)
        else:
            penalty = mismatch(r,c)
            if c[0]!=c[1]:
                require(penalty+mismatch(c,r)>=1)
            else:
                require(penalty==1)
        for x in left:
            sx,dx = (i,x%16384),(2-j,x>>14)
            for y in right:
                sy,dy = (k,y%16384),(2-l,y>>14)
                miss = int(not (one[x] and two[y])) if compatible else penalty
                add((sx,dy),(sy,dx),miss)
    return contact,tests


def classes():
    require(len(NAMED)==36)
    require(Counter(map(role,NAMED))=={63:1,175:1,455:33,0:1})
    support = {455,399,903,231,483}
    for r in sorted(NAMED):
        t = role(r)
        if t==0:
            continue
        x,y = r
        require(positive(x,t)==positive(y,t))
        m = t if positive(x,t) else 4095-t
        require(int(f"{m:012b}"[::-1],2)==4095-m)
        dist = max((x^m).bit_count(),(y^m).bit_count())
        require(dist<= (3 if t==455 else 1))
        if t==455:
            for k in r:
                word = k if m==455 else 4095-k
                support.update((word,4095-int(f"{word:012b}"[::-1],2)))
        if t==63:
            require(r==A and [int(f"{k:012b}"[::-1],2) for k in r]==[31,127])
        if t==175:
            require(max((x^4032).bit_count(),(y^4032).bit_count())<=3)
    require(sorted(support)==[195,199,227,231,391,399,451,455,463,483,487,903,911,967,975])
    print("[CERTIFIED] B support",sorted(support))


def controls(cases):
    # Both directions of the reflected-edge rule are tested on a
    # non-symmetric example with all four pencil words different.
    row = [((63,63),1,[2+(3<<14)],[5+(7<<14)])]
    a,b = ((1,2),(1,7)),((0,5),(2,3))
    require(transitions(cases,row,(2,127))[0]=={(a,b):1,(b[::-1],a[::-1]):1})
    require(potential({(1,2):1,(2,3):0,(3,2):0,(3,4):1})=={1:2,2:1,3:1,4:0})
    bad = [
        {(1,1):1}, {(1,2):1,(2,3):0,(3,1):0},
        {(1,2):1,(2,3):1,(3,4):1,(4,5):1},
        {(1,2):-1}, {(1,2):2}, {}
    ]
    for test in bad:
        try:
            potential(test)
        except ValueError:
            continue
        raise AssertionError("invalid graph accepted")
    demo = {(31,127):{(63,63):2}}
    errors = ["", "P 31 127 63 63 0 1 1 1 1", "P 31 127 63 63 1 0 1 2",
              "P 31 127 63 63 1 1 1 1 268435456","P 31 127 63 63 1 2 1 2 1 3",
              "P 31 127 63 63 1 1 1 1", "P 31 127 63 63 1 1 1 1 -1"]
    for line in errors:
        try:
            parse(line.splitlines(),demo)
        except ValueError:
            continue
        raise AssertionError("invalid projection accepted")
    require(mismatch(EXTRA,(0,127))==0 and mismatch((0,127),EXTRA)==1)
    require(mismatch(A,EXTRA)==0 and mismatch(EXTRA,A)==1)
    for r in (0,1):
        for c in (0,1):
            for p in range(4):
                h,l = divmod(p,2)
                if r:
                    h,l = l,h
                if c:
                    h,l = 1-l,1-h
                j = p if r==c else 2*(p%2)+p//2
                require(h*2+l==j^(3*c))
    require(not bit_test(3968,(455,455),63,455,0,0,2))
    print("[CERTIFIED] reflected edge and zero cycle, negative controls",len(bad)+len(errors))


def verify(graph,lines):
    cases = templates()
    controls(cases)
    classes()
    groups = parse(lines,graph)
    contact = Counter()
    edges = tests = products = vertices = 0
    require(NAMED<=set(graph))
    for row,data in sorted(groups.items()):
        products += sum(len(x)*len(y) for c,k,x,y in data)
        cs,n = transitions(cases,data,row)
        tests += n
        pc = potential(cs)
        contact[max(pc.values())+1] += 1
        vertices += len(pc)
        edges += len(cs)
    print("[CERTIFIED] rows",len(graph),"comparisons",len(list(requests(graph))),
          "products",products,"edges",edges,"vertices",vertices)
    print("[CERTIFIED] contact heights",sorted(contact.items()),"corner tests",tests)


def main():
    require(__debug__ and sys.argv[1:] in ([],["inputs"]))
    graph = read_edges([Path("active.txt").read_text()])
    if sys.argv[1:]:
        rows = list(requests(graph))
        print(len(rows))
        for vals in rows:
            print(*vals)
    else:
        verify(graph,Path("projections.log").read_text().splitlines())


if __name__=="__main__":
    main()
