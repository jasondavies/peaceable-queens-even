"""[CERTIFIED] Domains, integer bands and the prescribed price."""
from fractions import Fraction as F
from panels import other
from itertools import product
from math import lcm
from pathlib import Path


ROOT = Path(__file__).resolve().parent
LOSS = F(1, 144)
SHORT = (16, 18, 20, 28, 30, 32, 40, 42, 54)
EXTRA = [(n, 1) for n in (44, 52, 56, 64)]+[(n, 2) for n in (66, 78, 90, 102)]
T = F(1, 2)
P = (F(1, 4), F(1, 4))
U, V = (0, T), (T, T)
A, B = (0, 1), (T, 1)
C, D = (0, F(11, 4)), (T, F(11, 4))
E, G = (0, F(9, 2)), (T, F(9, 2))
TRI = {
    0: ((0, 0), P, U),
    1: (U, P, V),
    2: (U, A, V),
    3: (A, B, V),
    4: (A, B, D),
    5: (A, C, D),
    16: (C, D, G),
    17: (C, E, G),
}
ORIENT = [(0, 4), (3, 4), (0, 3)]


def check(x):
    if not x:
        raise ValueError("certificate failure")


def total(n):
    return (7*n*n+12)//24


def finite():
    for n in SHORT:
        for j in range(1, n//2+1):
            if 2*((n//2)**2-j*j) > total(n)-LOSS*j*j:
                yield n, j
    yield from EXTRA


class Panel:
    def __init__(self, name, d, zone, kind, sign=0, fixed=None, pins=None):
        self.name = name
        self.d = d
        self.axis = 1 if d > 0 else -1
        self.m = 12 if d > 0 else 14
        self.level = ORIENT[sign]
        self.fixed = fixed
        self.pins = {} if pins is None else pins
        self.zone = tuple((F(x), F(y)) for x, y in zone)
        self.kind = kind
        self.unit = set()
        self.freq = []
        self.f = []
        self.factor = []
        self.price = []
        for a, t in self.zone:
            q = self.axis*a
            self.f.append(q+t)
            if fixed:
                n, j, k = fixed
                w = [F(1, k)]*k
                self.unit.update(range(k))
                self.factor.append(F(1))
                self.price.append(F(2*j, n))
            else:
                self.factor.append(1-F(q, 6))
                self.price.append(F(t, 6))
                if kind == 'simple':
                    half = [a]
                elif kind == 'thin':
                    half = [F(a, 3)]*3
                    self.unit.update((0, 1, 2, 4, 5, 6))
                else:
                    check(kind in ('near', 'one'))
                    half = [a, t]
                    if kind == 'one':
                        self.unit.update((1, 3))
                w = [*half, 1-2*sum(half), *reversed(half)]
            check(min(w) >= 0 and sum(w) == 1)
            self.freq.append(w)
        check(all(0 <= self.price[i] <= b for i, b in enumerate(self.factor)))
        self.count = len(self.freq[0])
        self.dim = range(len(self.zone))
        self.bands = range(self.count)
        self.last = self.count-1
        self.width = lcm(*(u.denominator for row in self.freq for u in row))
        self.sub = lcm(4, self.width, *(s.denominator for s in self.f))

    def limit(self, i, j):
        if self.fixed:
            n, v, k = self.fixed
            return F(total(n)-LOSS*v*v, k*k)
        a, t = self.zone[i]
        b, u = self.zone[j]
        r = F(2*(7*self.d*self.d//12)+1, self.d*self.d)
        return 42-7*self.axis*(a+b)+r*a*b-LOSS*t*u

    def mask(self, x):
        if self.fixed:
            n, _, k = self.fixed
            b = (self.m*k-n)//2
            return sum(1 << i for i in range(self.m) if b <= x+k*i < b+n)
        v = 3 if self.kind == 'thin' else 1
        if self.axis > 0:
            return 4095 - int(x < v)-2048*int(x > self.last-v)
        return 16383 - int(x <= self.last-v)-8192*int(x >= v)

    def positions(self, x):
        # Coordinates scaled by 2 and trapezoid weights scaled by 4.
        if x in self.unit:
            return [(1, 4)]
        if x+x == self.last:
            return [(0, 1), (1, 2), (2, 1)]
        return [(0, 2), (2, 2)]

    def chambers(self, x):
        for y in self.bands:
            for h in ((0, 1) if x+y == self.last else (int(x+y > self.last),)):
                for l in ((0, 1) if x == y else (int(x < y),)):
                    yield x, y, h, l

    def mate(self, p, z):
        x, y, h, l = p
        if z < 2*self.m:
            return y, x, h, 1-l
        return self.last-y, self.last-x, 1-h, l

    def share(self, p, t):
        # Four times the conditional probability inside the y band.
        x, y, h, l = p
        if x+y == self.last and x == y:
            if x in self.unit:
                return 1
            return 2*int(h == l) if t == 1 else 4*int(h == t//2 and l != h)
        if x+y == self.last:
            return 2*t if h else 4-2*t
        if x == y:
            return 4-2*t if l else 2*t
        return 4


def panels():
    for sign, label in ((1, 'p'), (-1, 'm')):
        for index, zone in TRI.items():
            for r in ((1, 2) if index == 0 else (0,)):
                yield Panel(f'{label}{index}_{r}', sign, zone,
                            'near' if index == 0 else 'simple', r)
    for d, j in ((2, 1), (-2, 1), (3, 2)):
        k = 2*(abs(d)+j)
        zone = ((0, 0), (F(abs(d), k), F(j, k)))
        for r in (1, 2):
            yield Panel(f'edge{d}_{j}_{r}', d, zone, 'one' if j == 1 else 'near', r)
    zone = ((0, 0), (T, F(1, 6)))
    yield Panel('thinl', 3, zone, 'thin', 2)
    for code in ('00', '01', '10', '110', '111'):
        pins = {1: (3, int(code[0])), 5: (8, int(code[1]))}
        if len(code) == 3:
            pins[2] = (3, int(code[2]))
        yield Panel('thin'+code, 3, zone, 'thin', 1, pins=pins)
    for n, j in finite():
        k = n//12 if n in (52, 64) else (n+11)//12
        d = 6*k-n//2
        yield Panel(f'n{n}_{j}', d, [(F(abs(d), k), F(j, k))],
                    'fixed', fixed=(n, j, k))


def coverage():
    found = list(panels())
    labels = {p.name+'.txt' for p in found}
    check(len(found) == len(labels) == 124)
    check(labels == set(other()))
    check(len(list(finite())) == 94)
    for i, j, k in product((0, 1), repeat=3):
        q = {1: i, 5: j, 2: k}
        check(sum(all(q[b] == val for b, (_, val) in p.pins.items())
                  for p in found if p.pins) == 1)
    for p in found:
        for x in p.bands:
            ps = set(p.chambers(x))
            for v in ps:
                for z in (0, 2*p.m):
                    w = p.mate(v, z)
                    check(w in set(p.chambers(w[0])) and p.mate(w, z) == v)
            for t, _ in p.positions(x):
                for y in p.bands:
                    check(sum(p.share(v, t) for v in ps if v[1] == y) == 4)
    return found
