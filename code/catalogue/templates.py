"""[CERTIFIED] Decode the compact even-side catalogue in one orientation."""
from classify import HERE, SYMBOLIC_FROM, error, Model, output, require
from functools import cache
from itertools import combinations, product
from progression import K, START
import sys


@cache
def rules(r):
    """Locate the actual toggles on the long progression before translation."""
    result = []
    for record in HERE.joinpath("catalogue.txt").read_text().splitlines():
        v = tuple(map(int, record.split()))
        if v[0]!=r:
            continue
        edits = tuple((-1,0) if j else () for j in v[5:9])
        a = Model(K, r%12, v[1:5], edits)
        sums, diffs = output(a, v[9:])
        data = (a.rows[1], a.cols[1], a.s, sorted(sums), (a.l, 0, a.r),
                sorted(diffs), a.t+v[9], a.t+v[10])
        result.append((v,data))
    return result


def translate(x, u):
    """Substitute k = START + u in the decoded coordinates and counts."""
    if isinstance(x, (tuple,list)):
        return type(x)(translate(y,u) for y in x)
    if isinstance(x,int):
        return x
    return x.a+u*x.b+x.c*u*(u-1)//2


def templates(n):
    """Yield white axis intervals, pencil rules and agreement counts."""
    require(n>=12 and n%2==0)
    for row,data in rules(n%24):
        if 100*error(row)<=n:
            yield translate(data,n//12-START)


def tiny(n):
    """Balanced placements in one orientation for n below 12."""
    require(2<=n<12 and n%2==0)
    if n%4:
        return
    t = 7*n*n//48
    w = [(i,j) for i in range(n//2) for j in range(n) if j%(n//2)<n//4]
    b = [(n-1-i,n-1-j) for i,j in w]
    for white in combinations(w,t):
        s = {i+j for i,j in white}
        d = {i-j for i,j in white}
        allowed = [(i,j) for i,j in b if i+j not in s and i-j not in d]
        for black in combinations(allowed,t):
            yield white,black


def check_tiny():
    for n,expected in zip(range(2,12,2),(0,72,0,416,0),strict=True):
        results = set()
        first = list(tiny(n))
        for swap,y,x in product((0,1),repeat=3):
            def position(i,j):
                if swap:
                    i,j = j,i
                return (n-1-i if y else i,n-1-j if x else j)
            for pair in first:
                results.add(tuple(frozenset(position(*p) for p in army) for army in pair))
        require(8*len(first)==len(results)==expected)
    print("[CERTIFIED] local counts on sides 2, 4, 6, 8, 10 are 0, 72, 0, 416, 0")


def cuts(points, changes):
    """Coordinates where a line changes from its predecessor."""
    result = set(points)
    for t in changes:
        result.symmetric_difference_update((t,t+1))
    return tuple(sorted(result))


def key(row, col, s, flip, d, change, w, b):
    # All four words start white and end black.
    return (tuple(x for pair in row for x in pair)[1:],
            tuple(x for pair in col for x in pair)[1:],
            cuts((s+1,),flip),cuts(d,change),w,b)


def dual(n, record):
    # Reverse each word and exchange colours. The sum coordinates run
    # from 1 to 2n-1 and the differences from 1-n to n-1.
    ends = (n,n,2*n+1,1)
    changes = [tuple(e-x for x in reversed(a))
               for e,a in zip(ends,record[:4],strict=True)]
    return (*changes,record[5],record[4])


def main():
    if len(sys.argv) == 2:
        n = int(sys.argv[1])
        total = 0
        for i, entry in enumerate(tiny(n) if n<12 else templates(n)):
            print(i, *entry)
            w, b = entry[-2:]
            total += 1 if n<12 or w==b else max(w,b)
        print("[CERTIFIED] labelled placements in the ball, eight orientations", 8*total)
    else:
        require(len(sys.argv) == 1)
        check_tiny()
        first_side = list(templates(SYMBOLIC_FROM))
        t = 7*SYMBOLIC_FROM**2//48
        require(len(first_side)==100 and sum(w==b for *_,w,b in first_side)==92)
        total = 8*sum(1 if w==b else t+1 for *_,w,b in first_side)
        require(total==752+64*(t+1)-16==4496032)
        print("[CERTIFIED] at 694 only 100 records, deficit 16 labelled placements")
        for first in (SYMBOLIC_FROM+2, 24*10**12, 24*(10**50+1)):
            for r in range(0, 24, 2):
                n = first+(r-first)%24
                results = set()
                for row, col, s, flip, d, change, w, b in templates(n):
                    require(min(w, b) == 7*n*n//48 and abs(w-b) <= 1)
                    require(n-8 <= s <= n+8 and len(flip) <= 14 and len(change) <= 107)
                    results.add(key(row,col,s,flip,d,change,w,b))
                expected = (4, 96, 32, 20, 36, 102)[(r % 12)//2]
                require(len(results) == expected)
                for t in results:
                    other = dual(n,t)
                    require(other in results and other != t)
        print("[CERTIFIED] 36 decoding checks, all dual pairs, no fixed points")


if __name__ == "__main__":
    main()
