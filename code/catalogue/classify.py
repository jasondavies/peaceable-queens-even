"""[CERTIFIED] Exhaustion of the price and switch windows on all even rays."""
from itertools import product
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
import sys

from progression import K, START, affine, ordered, require, span

FORM = ((9, 4, 1, 4), (4, 20, -12, 8),
        (1, -12, 13, -12), (4, 8, -12, 20))
SYMBOLIC_FROM = 694


def form(t):
    return sum(u*sum(a*b for a, b in zip(t, row, strict=True))
               for u, row in zip(t, FORM, strict=True))


@lru_cache(None)
def short(parity):
    terms = []
    for h, a, b, c in product(range(-14, 15, 2), range(-12+parity, 13, 2),
                              range(-24, 25, 2), range(-12+parity, 13, 2)):
        x = h, a, b, c
        q = form(x)
        if q <= 134:
            terms.append((x, q))
    return terms


def patterns(r):
    # Form on doubled displacements. M is zero or a single interchange.
    cost = 18+7*r*r % 48
    for t, q in short((r//2) % 2):
        for a in range(5):
            m = int(a!=4)
            if 12*(q+60*m) <= 35*cost:
                mask = tuple(int(i==a) for i in range(4))
                yield t, mask, tuple((-1,0) if b else () for b in mask)


@lru_cache(None)
def quadrant(s, d):
    u = max(0, min(s, d)+1)
    a = max(0, d+1)
    v = max(0, (s+d)//2+1-a)
    return (s+1)*u-u*(u-1)//2+v*(s+d+1-2*a)-v*(v-1)


def runs(n, cuts, flips):
    edges = ordered({0, n, *cuts, *(i+c for i in flips for c in (0, 1))})
    require(edges[0] == 0 and edges[-1] == n)
    out = ([], [])
    for l, r in zip(edges, edges[1:]):
        out[(1+sum(l >= a for a in cuts)+int(l in flips)) % 2].append((l, r))
    return out


class Model:
    def __init__(self, k, r, t, edits):
        n = self.n = 12*k+r
        self.k = k
        h, a, b, c = t
        j = h+a-b+c
        require(j % 2 == 0)
        self.j = j//2
        idx = tuple((n*i+2*u)//4 for i, u in zip((2, 1, 2, 3), t, strict=True))
        changes = [tuple(p+d for d in sub) for p, sub in zip(idx, edits, strict=True)]
        self.rows = runs(n, idx[:1], changes[0])
        self.cols = runs(n, idx[1:], changes[1]+changes[2]+changes[3])
        # 12 times each real centre before the small cut corrections.
        v = -h+2*a+b+2*c
        s0, lm, lp = 12*n+v, -4*n-v, 4*n-v
        self.s = s0//12
        self.l, self.r = -((-lm)//12), -((-lp)//12)
        self.sums = span((s0-84)//12+1, (s0+83)//12+1)
        self.diffs = span((lm-36)//12+1, (lm+35)//12+1)
        self.diffs.extend(range(-47, 48))
        self.diffs.extend(span((lp-36)//12+1, (lp+35)//12+1))
        require(self.diffs==ordered(self.diffs) and self.sums==ordered(self.sums))
        require(len(self.diffs)<=107 and len(self.sums)<=14)
        self.t = 7*n*n//48

    def white(self, d):
        return d < self.l or 0 <= d < self.r

    def rect(self, color):
        return product(self.cols[color], self.rows[color])

    def value(self, color):
        # Counts for the baseline, with reflected coordinates for black.
        n, l, r, s, z = self.n, self.l, self.r, self.s, 0
        if not color:
            l, r, s, z = 1-r, 1-l, 2*n-1-s, 1
        ans = 0
        for (a, b), (c, g) in self.rect(color):
            if not color:
                a, b, c, g = n-b, n-a, n-g, n-c
            for x, y in product((a, b), (c, g)):
                u, t = s-1-x-y, x-y-1
                piece = quadrant(u, t+l)-quadrant(u, t+z)+quadrant(u, t+r)
                ans += piece if (x == a) == (y == c) else -piece
        return ans-self.t

    def base(self):
        return self.value(1), self.value(0)

    def line(self, is_sum, i):
        out = []
        for w in (1, 0):
            count = 0
            if is_sum:
                z, l, r = (i+1)//2, (i-self.l+1)//2, (i-self.r+1)//2
                pieces = ((l, self.n), (r, z)) if w else ((0, r), (z, l))
                for (a, b), (c, g) in self.rect(w):
                    for lo, hi in pieces:
                        count += max(0, min(b, i-c, hi)-max(a, i-g, lo))
            else:
                z = (self.s-i+1)//2
                lo, hi = (0, z) if w else (z, self.n)
                for (a, b), (c, g) in self.rect(w):
                    count += max(0, min(b, g-i, hi)-max(a, c-i, lo))
            out.append(count)
        return tuple(out)

    def cross(self, s, d):
        require((s-d) % 2 == 1)
        x = (s-1-d)//2
        y = x+d
        for w in (1, 0):
            if (any(l <= x < r for l, r in self.cols[w]) and
                    any(l <= y < r for l, r in self.rows[w])):
                return 1 if w else -1
        return 0


def triple(pair, opposite=False):
    u, w = affine(pair[0])
    v, b = affine(pair[1])
    require(v==(-u if opposite else u))
    return u, w, b


def price(j, u, w, b):
    return 3*(w+b)-j*u


def add(x, y):
    return tuple(a+b for a, b in zip(x, y, strict=True))


class Chain:
    def __init__(self, a, parity):
        self.j = a.j
        ds = [d for d in a.diffs if d%2!=parity]
        ss = [s for s in a.sums if s%2==parity]
        self.ds, self.ss = [], []
        for d in ds:
            u, w, z = triple(a.line(False, d))
            require(u==(3 if -48<d<48 else 2))
            self.ds.append((1-2*int(a.white(d)), u, w, z))
        for s in ss:
            u, w, z = triple(a.line(True, s))
            require(u==1)
            self.ss.append((1-2*int(s<=a.s), u, w, z))
        self.bound = 0
        self.corrections = []
        for s in ss:
            one = []
            for i, d in enumerate(ds):
                y = a.cross(s, d)
                if y:
                    one.append((i, y))
            self.corrections.append(one)
        self.upper = []
        self.walk(False)

    def walk(self, collect, threshold=0):
        # Visit subsets in reflected Gray code order.
        j = self.j
        u = w = b = mask = 0
        ds = [c*z for c, z, _, _ in self.ds]
        dw = [c*z for c, _, z, _ in self.ds]
        db = [-c*z for c, _, _, z in self.ds]
        val = [price(j, *x) for x in zip(ds, dw, db, strict=True)]
        total = sum(max(v, 0) for v in val)
        n = len(self.ds)
        if collect:
            self.results = []
        for step in range(1 << len(self.ss)):
            if step:
                v = (step & -step).bit_length()-1
                mask ^= 1 << v
                c, t, y, z = self.ss[v]
                if (mask >> v) & 1 == 0:
                    c = -c
                u += c*t
                w += c*y
                b -= c*z
                for i, kind in self.corrections[v]:
                    delta = c*self.ds[i][0]
                    if kind == 1:
                        dw[i] += delta
                    else:
                        db[i] += delta
                    before = val[i]
                    after = before+3*delta
                    val[i] = after
                    total += max(after, 0)-max(before, 0)
            f0 = price(j, u, w, b)
            best = total+f0
            if not collect:
                # Maximize the two additional linear objectives F+w
                # and F+b for these sums. They force the slope to zero.
                self.bound = max(self.bound,
                    f0+w+sum(max(0,x+y) for x,y in zip(val,dw,strict=True)),
                    f0+b+sum(max(0,x+y) for x,y in zip(val,db,strict=True)))
                self.upper.append(best)
            elif best >= threshold:
                stack = [(0, best-threshold, u, w, b, 0)]
                while stack:
                    i, gap, f, g, h, bits = stack.pop()
                    if i == n:
                        self.results.append((f, g, h, mask, bits))
                        continue
                    x = val[i]
                    if gap >= x:
                        stack.append((i+1, gap-max(x, 0), f, g, h, bits))
                    if gap >= -x:
                        stack.append((i+1, gap-max(-x, 0), f+ds[i], g+dw[i], h+db[i],
                                      bits | (1 << i)))
        return max(self.upper)


def solve(r, t, edits):
    a = Model(K, r, t, edits)
    baseline = triple(a.base(), opposite=True)
    init = price(a.j, *baseline)
    x, y = [Chain(a, i) for i in (0, 1)]
    size = abs(a.j)+init+max(baseline[1:])+x.bound+y.bound
    require(abs(a.j)<=7 and size<=53<START)
    first, second = max(x.upper), max(y.upper)
    slack = init+first+second
    if slack < 0:
        return size, slack, 0, 0, []
    x.walk(True, -init-second)
    y.walk(True, -init-first)
    groups = defaultdict(list)
    for q in y.results:
        groups[-q[0]-baseline[0]].append(q)
    out = []
    for p in x.results:
        for q in groups[p[0]]:
            u, w, z = add(baseline, add(p[:3], q[:3]))
            require(u == 0)
            if min(w, z) >= 0:
                require(min(w, z) == 0 and w+z <= 1)
                out.append((w, z, p[3], p[4], q[3], q[4]))
    return size, slack, len(x.results), len(y.results), out


TABLE = ((1, 4, 0), (28, 80, 8), (17, 32, 0), (8, 20, 0), (15, 34, 1), (30, 94, 4))
HERE = Path(__file__).resolve().parent


def output(a, line):
    """Lists of physical sum centres and differences to flip from the baseline."""
    s, d = set(), set()
    for p in (0, 1):
        for index, lines, parity, target in ((0, a.sums, p, s), (1, a.diffs, 1-p, d)):
            sub = [x for x in lines if x % 2 == parity]
            mask = line[2+2*p+index]
            require(0 <= mask < 1 << len(sub))
            target.update(x for i, x in enumerate(sub) if (mask >> i) & 1)
    return s, d


def error(row):
    # Doubled disagreement from the reference. An interchange at
    # distance less than one from its cut adds twice the remaining gap.
    z = sum(abs(x)+m*max(0,4-2*abs(x)) for x,m in zip(row[1:5],row[5:9],strict=True))
    require(z%2==0)
    return z//2


# Coefficients by E, starting at zero. Surpluses are per colour.
LOCAL = (
    ((4,), ()),
    ((0,40,28,10,2), (0,0,4,2,0,2)),
    ((16,4,4,4,2,2), ()),
    ((0,10,6,4), ()),
    ((16,6,8,4), (0,0,0,0,0,1)),
    ((0,40,32,10,4,6,0,2), (0,0,2,2)),
)


def check(lines):
    seen = set()
    ns = 0
    for r in range(0, 24, 2):
        ax, even, either = TABLE[(r % 12)//2]
        found = set()
        scores = Counter()
        swaps = Counter()
        outside = Counter()
        by_error = Counter()
        for v in lines:
            if v[0] != r:
                continue
            require(len(v) == 15 and v not in seen)
            seen.add(v)
            # Only actual templates are needed for uniqueness. All cut
            # offsets below are constant along this progression.
            mask = v[5:9]
            require(set(mask)<={0,1} and sum(mask)<=1)
            require(all(abs(x)+2*m<=8 for x,m in zip(v[1:5],mask,strict=True)))
            a = Model(K,r%12,v[1:5],tuple((-1,0) if m else () for m in mask))
            sums,diffs = output(a,v[9:])
            require(all(-4<=x-a.n<=4 for x in [a.s,*sums]))
            for x in (a.l,a.r,*diffs):
                delta = [3*x-t*a.n for t in (-1,0,1)]
                require(any(isinstance(y,int) and abs(y)<=12 for y in delta))
            found.add(v[1:9])
            require(error(v)<=7)
            if error(v)==7:
                require(v[1:5] in ((-2,3,6,3),(2,-3,-6,-3)) and not any(mask))
                outside[v[1:5]] += 1
                require(v[9:11]==(0,0))
            scores[v[9:11]] += 1
            by_error[v[9],v[10],error(v)] += 1
            if any(mask):
                require(v[9:11] == (0, 0))
                swaps[mask.index(1)] += 1
        require(len(found) == ax)
        ends = [(-2,3,6,3),(2,-3,-6,-3)] if r%12==10 else []
        require(outside==Counter(ends))
        require(swaps == (Counter({0:2, 2:2}) if r%12 == 2 else Counter()))
        require(scores == Counter({(0, 0): even, (1, 0): either, (0, 1): either}))
        balanced,plus = LOCAL[(r%12)//2]
        for w,b,coef in [(0,0,balanced),(1,0,plus),(0,1,plus)]:
            require(all(by_error[w,b,i]==t for i,t in enumerate(coef)))
            require(scores[w,b]==sum(coef))
        least = max(12,100*(max(len(balanced),len(plus))-1))
        require(least+(r-least)%12==(12,506,508,306,500,706)[(r%12)//2])
        ns += even+2*either
    require(len(seen) == len(lines) == ns)


def catalogue():
    lines = []
    for r in range(0, 12, 2):
        largest = spread = side = tested = 0
        wins = Counter()
        for t, mask, cuts in patterns(r):
            tested += 1
            size, slack, x, y, win = solve(r, t, cuts)
            largest, spread, side = max(largest, slack), max(spread, size), max(side, x, y)
            if win:
                wins[sum(int(i != 0) for i in mask)] += 1
                lines.extend((r, *t, *mask, *row) for row in win)
        print("[CERTIFIED] residue", r, "tested", tested, "bound", spread, "slack", largest,
              "max list", side, "winning axes", wins[0], wins[1], wins[2])
    # The physical offsets and toggle masks repeat after a step of 12.
    # The archive includes both subprogressions for literal board checks.
    require(len(lines) == 290)
    lines.extend((r+12, *record) for r, *record in lines[:])
    check(lines)
    for broken in (lines[:-1], lines+[lines[0]], lines[1:]+[lines[0][:9]+(2, 1)+lines[0][11:]]):
        try:
            check(broken)
        except ValueError:
            continue
        raise ValueError("tamper accepted")
    print("[CERTIFIED] templates", len(lines), "rejected 3 count changes")
    return "".join(" ".join(map(str, row))+"\n" for row in sorted(lines))


if __name__ == "__main__":
    require(len(sys.argv) == 1)
    require(catalogue() == HERE.joinpath("catalogue.txt").read_text())
