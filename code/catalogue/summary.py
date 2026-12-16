"""Exact occupied areas, illustrated interchange and aggressor gap in one frame."""
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path
import sys

from classify import TABLE, error, quadrant
from progression import K, START, affine, ordered, require
from templates import key, rules, translate

# Worst area after a possible deletion is (a*n+b)/d in each residue.
MAXIMA = ((7,0,6),(33,-14,9),(33,-49,9),(10,-13,4),(33,-23,9),(51,-94,9))


def runs(lo, hi, cuts, changes):
    # All four white sets start at the left, before any specified toggles.
    ends = ordered({lo,hi,*cuts,*(i+t for i in changes for t in (0,1))})
    require(ends[0]==lo and ends[-1]==hi)
    return tuple((i,j) for i,j in zip(ends,ends[1:])
                 if (sum(i>=c for c in cuts)+(i in changes))%2==0)


def complement(pieces, lo, hi):
    end = lo
    out = []
    for i,j in pieces:
        require(end<=i<j<=hi)
        if end<i:
            out.append((end,i))
        end = j
    if end<hi:
        out.append((end,hi))
    return tuple(out)


def pair(n, rows, cols, s, d):
    white = tuple(rows),tuple(cols),s,d
    return white,tuple(map(complement,white,(0,0,1,1-n),(n,n,2*n,n)))


def patterns(n):
    # Four triangle centroids per sixth-by-sixth square, scaled by 36.
    parts = Counter()
    for i,j in product(range(6),repeat=2):
        for u,v in ((1,3),(3,1),(3,5),(5,3)):
            y,x = 6*i+u,6*j+v
            d = y-x
            require(all(t%36 for t in (9*n-x,27*n-x,y+x,-12*n-d,d,12*n-d)))
            p = ((9*n-x+35)//36,(27*n-x+35)//36,n-(y+x>36),
                 (-12*n-d+35)//36,int(d<0),(12*n-d+35)//36)
            parts[p] += 1
    require(sum(parts.values())==144)
    for (a,c,s,l,z,w),m in parts.items():
        yield m,pair(n,[(0,n//2)],[(0,a),(n//2,c)],((1,s+1),),((1-n,l),(z,w)))


@cache
def intersect(a,b):
    return tuple((max(x,l),min(y,u)) for x,y in a for l,u in b if max(x,l)<min(y,u))


@cache
def count(rect):
    if not all(rect):
        return 0
    ans = 0
    for row,col,s,d in product(*rect):
        for i,j in product(row,col):
            sign = 1 if (i==row[0])==(j==col[0]) else -1
            a,b = s[0]-2-i-j,s[1]-2-i-j
            c,e = d[0]-1+j-i,d[1]-1+j-i
            ans += sign*(quadrant(b,e)-quadrant(a,e)-quadrant(b,c)+quadrant(a,c))
    return ans


def distances(n):
    ref = list(patterns(n))
    require(all(sum(weight*count(r[i]) for weight,r in ref)==21*n*n for i in (0,1)))
    records = [data for _,data in rules(n%12)]
    if n%12==2:
        h,a,t,T = n//2,n//4,n//3,7*n*n//48
        require(records[83]==([(0,h-1),(h,h+1)],[(0,a+1),(h+1,n-a)],n,[n],
                              (-t-1,0,t+1),[],T,T))
    for row,col,s,flips,(l,z,u),toggles,w,b in records:
        sets = pair(n,row,col,runs(1,2*n,[s+1],flips),runs(1-n,n,[l,z,u],toggles))
        require((count(sets[0]),count(sets[1]))==(w,b))
        mass = [0,0]
        for weight,ideal in ref:
            for i,j in product((0,1),repeat=2):
                overlap = count(tuple(map(intersect,sets[i],ideal[j])))
                mass[i^j] += weight*overlap
        same,opposite = mass
        yield 144*(w+b)+42*n*n-2*same-opposite,int(w!=b)


def separation():
    # Scale side 12 to 72. Test the four triangle centroids in each cell.
    def label(y,x):
        v = y<36, x<18 or 36<=x<54, x+y<72, y-x< -24 or 0<y-x<24
        return int(all(v))-int(not any(v))
    points = [(6*i+a,6*j+b) for i,j in product(range(12),repeat=2)
              for a,b in ((1,3),(3,1),(3,5),(5,3))]
    gaps = []
    palette = [set() for _ in points]
    for swap,r,c in product((0,1),repeat=3):
        def compare(y,x):
            if swap:
                y,x = x,y
            return label(72-y if r else y,72-x if c else x)
        gaps.append(sum(label(y,x)!=compare(y,x) for y,x in points))
        for colours,point in zip(palette,points,strict=True):
            colours.add(compare(*point))
    require(sorted(gaps)==[0,168,180,180,336,336,336,336])
    require(sum(t=={0} for t in palette)==112)
    require(all(t=={0} or {-1,1}<=t for t in palette))
    print('[CERTIFIED] 576 triangles, least normalized separation 7/24, uncovered 7/36')


@cache
def areas(r):
    return [(affine(x),m) for x,m in distances(12*K+r)]


def verify():
    for r in range(0,12,2):
        n = 12*K+r
        i = r//2
        require(7*r*r%48==(0,28,16,12,16,28)[i])
        a,b,d = MAXIMA[i]
        _,balanced,surplus = TABLE[i]
        peak = 0
        require(144%d==0 and 3*a<=17*d and b<=0)
        cap = (a*n+b)*(144//d)
        data = areas(r)
        require(len(data)==balanced+2*surplus)
        require(sum(m for _,m in data)==2*surplus)
        require(int(surplus>0)==(0,1,0,0,1,1)[i])
        for (inc,base),m in data:
            # Direct polynomial identity on the whole ray k >= START.
            x = inc*K+base
            require(0<=x and x+144*m<=cap)
            peak += int(x+144*m==cap)
        require(peak==2)
        print('[CERTIFIED] residue',r,'templates',len(data),'worst area',(a,b,d),
              'attaining templates',peak)
    print('[CERTIFIED] labelled swap 83 on both progressions, occupied distance <= 17n/3')


def pack(bits):
    return int(''.join('1' if x else '0' for x in bits),2)


def local(n):
    k,r = divmod(n,12)
    t = 7*n*n//48
    require(k>=1 and r%2==0)
    for (v,data),((inc,base),m) in zip(rules(n%24),areas(r),strict=True):
        if 100*error(v)<=n:
            require(m==sum(v[9:11]))
            rec = translate(data,k-START)
            require(rec[-2:]==(t+v[9],t+v[10]))
            yield v,rec,k*inc+base,m


def physical(n,v,rec):
    # Match every physical label, including both exceptional axis lines.
    row,col,s,flip,(l,z,u),toggle,_,_ = rec
    move = v[5:9].index(1) if any(v[5:9]) else 4
    h,a,b,c = cuts = tuple((i*n+2*j)//4 for i,j in zip((2,1,2,3),v[1:5],strict=True))
    ends = [set([h]),{a,b,c}]
    if move<4:
        at = cuts[move]
        ends[int(move!=0)].update((at-1,at+1))
    require(row[0][0]==col[0][0]==0)
    require(tuple(tuple(sorted(w)) for w in ends)==key(*rec)[:2])
    require(z==0 and abs(3*l+n)<=12 and abs(3*u-n)<=12)
    require(all(abs(t-n)<=4 for t in [s,*flip]))
    diffs = [d for d in range(1-n,n) if abs(d)<=4 or abs(3*abs(d)-n)<=12]
    require(set(toggle)<=set(diffs))
    sm = pack((t<=s)^(t in flip) for t in range(n-4,n+5))
    dm = pack((d<l or 0<=d<u)^(d in toggle) for d in diffs)
    return n,*v[1:5],move,*v[9:11],sm,dm


def compare(mode,path):
    require(mode in ('fast','verify'))
    sizes = (range(12,744,2) if mode=='verify'
             else (12,14,16,18,20,100,102,104,106,108,110,694,696))
    expected = {}
    for n in sizes:
        for v,rec,d,_ in local(n):
            row = physical(n,v,rec)
            require(row not in expected)
            expected[row] = d
    actual = [tuple(map(int,line.split())) for line in Path(path).read_text().splitlines()]
    require(sorted(actual)==sorted((*row,d) for row,d in expected.items()))
    require(len(actual)==(13656 if mode=='verify' else 276))
    print('[CERTIFIED] matched all normalized labels and',len(actual),'literal polygon areas')


if __name__=='__main__':
    require(len(sys.argv)<=3)
    if len(sys.argv)==2:
        from fractions import Fraction
        n = int(sys.argv[1])
        top = max((Fraction(d,144)+m for _,_,d,m in local(n)),default=None)
        print(top if top is not None else 'No placements in the ball.')
    else:
        separation()
        verify()
        if len(sys.argv)==3:
            compare(*sys.argv[1:])
