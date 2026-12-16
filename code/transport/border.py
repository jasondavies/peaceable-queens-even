"""[CERTIFIED] Integer boundary recounts and signed endpoint prices."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

STAR = Path(__file__).resolve().parent
import project


def check(p, message):
    if not p:
        raise ValueError(message)


def reject(f,*args):
    try:
        f(*args)
    except ValueError:
        return 1
    raise ValueError("negative test passed")


def signed(prices,emit=True):
    endpoints = [j for a,b in project.bands for j in (a,b-1)]
    check(len(set(endpoints))==12, "distinct")
    for name,limit in (("p",704),("c",831)):
        w = prices[name][0]
        check(max(map(abs,w))<=project.D, "size")
        scores = [384*sum(max(0,t*w[j])**2 for j in endpoints) for t in (-1,1)]
        check(scores[0] == scores[1] <= limit*project.D**2, "signed")
        if emit:
            print("[CERTIFIED] endpoint squares",name,scores[0],"unit",project.D**2)
    check(384*12 <= 68**2 and F(1,4)+831 <= 29**2, "square allowance")


def ref(axis,i,k):
    if axis==0:
        return int(i<3*k or 6*k<=i<9*k)
    if axis==1:
        return int(i<6*k)
    if axis==2:
        return int(i<12*k)
    return int(-4*k<=i<0 or i>=4*k)


def strip(k,d,sign,shift=0):
    check(1<=d<=k//2 and sign in (-1,1), "guard")
    size = 12*k
    s_hits = Counter()
    d_hits = Counter()
    counts = []
    by_colour = Counter()
    # Section 5 uses s=x+y+1 and the transpose of these axes.
    extra = (set(),set())
    tails = (set(),set())
    missed = (set(),set())
    cells = 0
    for axis,hi in product(range(2),repeat=2):
        start = size if hi else -d
        if sign<0:
            start = size-d if hi else 0
        inset = d if sign<0 and axis==1 else 0
        for i in range(start,start+d):
            count = 0
            wrong = 0
            for o in range(inset,size-inset):
                x,y = (o,i) if axis else (i,o)
                r,c = ref(0,x,k),ref(1,y,k)
                s,z=x+y,x-y
                cells += 1
                check(ref(axis,i,k) == 1-hi, "border colour")
                if r!=c:
                    if sign>0:
                        check(3*k-d<=s+1<=21*k+d and ref(2,s,k)==1-hi, "wrong colour")
                        # Only one side of the sum switch is available here.
                        wrong += int(s+1<=3*k or s+1>=21*k or
                                     135*abs(s+1-size)<=8*size+135)
                    continue
                ok = r == ref(2,s,k) == ref(3,z+shift,k)
                count += ok
                by_colour[r] += ok
                if ok == (sign<0):
                    check(-9*k<=z<9*k, "active difference")
                    d_hits[z] += 1
                    if sign<0:
                        check(0<=s<24*k, "active sum")
                        s_hits[s] += 1
                    # Allow one-sided errors to the full prefix bounds.
                    # Use the actual sign of the reference pencils at ties.
                    tail = s+1<=3*k or s+1>=21*k
                    centre = 135*abs(z)<=12*size+270
                    outer = 135*abs(abs(z)-4*k)<=4*size+90
                    end = 135*(9*k-abs(z))<=2*size
                    if sign<0:
                        if tail:
                            tails[r].add(s)
                        else:
                            check(135*abs(s+1-size)>8*size+135, "inner sum")
                            if k>=10*d:
                                check(not centre,"middle difference")
                            if outer or end:
                                missed[r].add(z)
                    else:
                        check(not end, "outer edge")
                        if centre or outer:
                            extra[r].add(z)
            check(135*wrong<=8*size+4*d*135, "wrong-line budget")
            counts.append(count)
    expected = 14*k*d - d*d*(sign>0)
    check(sum(counts)==expected and min(counts)>=3*k, "total")
    check(cells==48*k*d-4*d*d*(sign<0), "size")
    for r in (0,1):
        check(by_colour[r]<=7*k*d,"cost by colour")
        check(len(tails[r])<=3*k,"tail sums")
        check(135*(len(missed[r])-10)<=10*size,"padding bands")
        check(135*(len(extra[r])-10)<=20*size,"cropping bands")
    for c in (d_hits,s_hits):
        check(max(c.values(),default=0)<=d, "overlap")
    if sign>0:
        # In the outer square the four noncorner strips miss d^2.
        # Exactly that many reference agreements occur at the corners.
        corners = 0
        for i,j in product(range(1,d+1), repeat=2):
            for x,y,want in ((-i,-j,i>j),(size-1+i,size-1+j,i>=j),
                             (-i,size-1+j,False),(size-1+i,-j,False)):
                hit = ref(0,x,k)==ref(1,y,k)==ref(2,x+y,k)==ref(3,x-y,k)
                check(hit==want, "corner")
                corners += hit
        check(sum(counts)+corners==14*k*d,"outer total")
    return cells


def arbitrary(k,d,trial):
    # Four binary families on the larger square, including one unused sum.
    size = 12*k
    v = 1+trial+64*k+2048*d
    def bit(f,i):
        nonlocal v
        v = (1664525*v+1013904223) % (1<<32)
        return ref(f,i,k)^int((v>>24)<(1,12,50,128)[trial%4])
    r = {i:bit(0,i) for i in range(-d,size+d)}
    c = {i:bit(1,i) for i in range(-d,size+d)}
    s = {i:bit(2,i) for i in range(-2*d,2*(size+d))}
    z = {i:bit(3,i) for i in range(-size-2*d,size+2*d)}
    y = sum(s[i]!=ref(2,i,k) for i in range(2*size))
    y += sum(z[i]!=ref(3,i,k) for i in range(-9*k,9*k))
    a = [r,c]
    for sign in (1,-1):
        border = ([*range(-d,0),*range(size,size+d)] if sign==1 else
                  [*range(d),*range(size-d,size)])
        if sign<0:
            for axis in range(2):
                for i in border:
                    a[axis][i] = ref(axis,i,k)
        t = sum(a[f][i]!=ref(f,i,k) for f in range(2) for i in border)
        h = sum(a[f][i]!=ref(f,i,k) for f in range(2) for i in range(size))
        def good(i,j):
            return r[i]==c[j]==s[i+j]==z[i-j]
        total = sum(good(i,j)+good(j,i) for i in border for j in range(size))
        total += sign*sum(good(i,j) for i in border for j in border)
        if sign==1:
            check(total <= 14*d*k+3*d*d+(d+t)*(y+h)-3*k*t, "added")
        else:
            check(t==0 and total >= 14*d*k-d*(y+h), "removed")


def estimates():
    floors = sorted({(7*i*i)%48 for i in range(0,48,2)})
    check(floors == [0,12,16,28], "residue")
    q = F(81,1000000)
    check(1120*q<F(1,7) and 1232*q+F(1,43500)<F(1,10), "exception")
    check(14<=173000*q and F(17001,1000)<=210000*q and F(7,2)<=43500*q, "orient")
    check(12000<=210000 and 4000<=43500, "crop")
    check(768*9<=27100 and 768<=8700, "slots")
    check(97*(136+4*97)+12*270<=3*27100 and 97*58+12*87<=3*8700,"error")
    check(270**2>9*(67+12*270+68**2) and 2*270*87>9*(12*87+2*68*29)
          and 87**2==9*29**2 and 270==54*5,"cap")
    check(100*(12*270+5)<12*27100-2 and 100*87==8700,"ball")
    print("[CERTIFIED] even remainders",*floors,"orientation",q)


def main(mode):
    check(mode in ("fast","verify"), "mode")
    limits = (16,4) if mode=="fast" else (80,16)
    prices = project.fields(STAR.joinpath('fields.txt').read_text())[0]
    signed(prices)
    estimates()
    bad = 0
    for key,idx in (('p',0),('c',44)):
        v = prices[key][0]
        w,v[idx] = v[idx],project.D+1
        bad += reject(signed,prices,False)
        v[idx] = w
    bad += reject(strip,7,4,1)
    bad += reject(strip,19,2,-1,1)
    cells = sets = tests = 0
    for k in range(2,limits[0]+1):
        for d in range(1,min(k//2,5)+1):
            for sign in (-1,1):
                cells += strip(k,d,sign)
                sets += 1
            for trial in range(limits[1]):
                arbitrary(k,d,trial)
                tests += 2
    print("[CERTIFIED] strip tests",sets,"cells",cells,"irregular assignments",tests)
    print("[CERTIFIED] two colours, clipped sums, one-sided difference bands and corner budgets")
    print("[CERTIFIED] rejected",bad,"changes")


if __name__ == '__main__':
    main(sys.argv[1])
