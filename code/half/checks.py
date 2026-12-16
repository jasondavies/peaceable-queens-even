"""[CERTIFIED] Independent domain, carry, and small-board checks."""
from collections import Counter
from fractions import Fraction as F
from panels import other
from itertools import combinations, product
from math import lcm
import subprocess
import sys

from compare import assess, encode, limits, panel, parse, tiny
from domains import ROOT, LOSS, TRI, SHORT, EXTRA, check, coverage, total


def atlas(ps):
    def cross(u, v, w):
        return (v[0]-u[0])*(w[1]-u[1])-(w[0]-u[0])*(v[1]-u[1])

    def apart(t, u):
        return any(all(cross(t[j-1], t[j], w) <= 0 for w in u) for j in range(3))

    area = 0
    triangles = []
    for raw in TRI.values():
        a, b, c = raw
        for x, y in raw:
            check(0 <= x <= F(1, 2) and x <= y <= F(9, 2))
        if cross(a, b, c) < 0:
            b, c = c, b
        check(cross(a, b, c) > 0)
        area += cross(a, b, c)
        triangles.append((a, b, c))
    check(area == F(17, 4))
    for t, u in combinations(triangles, 2):
        check(apart(t, u) or apart(u, t))

    def levels(match):
        found = [p.level for p in ps if match(p)]
        check(sorted(found) in ([(0, 4)], [(0, 3), (3, 4)]))

    for t in TRI.values():
        for d in (-1, 1):
            levels(lambda p: p.zone == t and p.d == d and len(p.zone) == 3
                   and min(v[2] for v in p.freq) >= 0)
    for d, j in ((2, 1), (-2, 1), (3, 2)):
        k = 2*(abs(d)+j)
        edge = ((0, 0), (F(abs(d), k), F(j, k)))
        levels(lambda p: p.zone == edge and p.d == d)
    thin = [p for p in ps if p.kind == 'thin']
    check(len(thin) == 6)
    for p in thin:
        check(p.d == 3 and p.zone == ((0, 0), (F(1, 2), F(1, 6))))
        check(p.level == ((3, 4) if p.pins else (0, 3)))
    check(sum(bool(p.pins) for p in ps) == 5)
    small = set()
    extra = set()
    for k in range(1, 11):
        for d in range(-2, 4):
            n = 12*k-2*d
            if n <= 14:
                continue
            if k < 2*abs(d):
                small.add(n)
            else:
                for j in range(1, abs(d)):
                    if (d, j) != (3, 1) and k < 2*(abs(d)+j):
                        extra.add((n, j))
    check(small == set(SHORT) and extra == set(EXTRA))
    required = {(n, j) for n in small for j in range(1, n//2+1)
                if 2*((n//2)**2-j*j) > total(n)-LOSS*j*j} | extra
    check({p.fixed[:2] for p in ps if p.fixed} == required)
    print('[CERTIFIED]', len(triangles), 'disjoint interiors, area', F(area, 2),
          'on each sign,', len(extra), 'short ray exceptions,', len(required), 'finite cases')


def sample(p):
    # Use entire residue sets with independent uniform triangle jitters.
    if p.fixed:
        n, j, k = p.fixed
        return n, j, k, [F(1)]
    if len(p.zone) == 2:
        k = (12 if p.kind == 'thin' else 4*int(1+abs(p.d)))
        if p.kind == 'near':
            k = 20
        a, t = p.zone[1]
        v = F(abs(p.d), a*k)
        return 12*k-2*p.d, int(k*v*t), k, [1-v, v]
    k = lcm(*(s.denominator for v in p.zone for s in v))*3
    d = int(p.axis*sum(x for x, _ in p.zone)*F(k, 3))
    j = int(sum(y for _, y in p.zone)*F(k, 3))
    return 12*k-2*d, j, k, [F(1, 3)]*3


def bands(p):
    n, j, k, w = sample(p)
    b = (p.m*k-n)//2
    check(0 <= b and j <= n//2 and sum(w) == 1 and min(w) >= 0)
    mix = lambda q: sum(w[i]*q[i] for i in p.dim)
    check(k*(6-mix(p.f)) == n//2-j)
    check(n*mix(p.price) == 2*j*mix(p.factor) and mix(p.factor) > 0)
    check(k*k*sum(w[i]*w[v]*p.limit(i, v) for i, v in product(p.dim, repeat=2))
          <= total(n)-LOSS*j*j)
    labels = []
    for i in p.bands:
        length = k*mix([u[i] for u in p.freq])
        check(length == int(length) and length >= 0)
        if i in p.unit:
            check(length == 1)
        labels += [i]*int(length)
    check(len(labels) == k)
    for x in range(k):
        for i in range(p.m):
            loc = i*k+x-b
            check(((p.mask(labels[x]) >> i) & 1) == (0 <= loc < n))
            if 0 <= loc < n:
                check((loc < n//2) == (i < p.m//2))
    counts = Counter()
    probes = [(1, 2), (2, 1), (3, 4), (4, 3)]
    for x, y, (u, v) in product(range(k), range(k), probes):
        h = int(5*(x+y)+u+v > 5*k)
        l = int(5*x+u < 5*y+v)
        counts[labels[x], labels[y], h, l] += 1
    chambers = {s for x in p.bands for s in p.chambers(x)}
    check(set(counts) <= chambers)
    for s in chambers:
        x, y, _, _ = s
        for col in (0, 2*p.m):
            check(counts[s] == counts[p.mate(s, col)])
        area = labels.count(x)*labels.count(y)
        check(4*counts[s] == area*sum(c*p.share(s, z) for z, c in p.positions(x)))
    return 4*k*k



def pack(n, cols):
    # Weighted vertex cover lower bound by packing conflicting pairs.
    h = n//2
    a, b = n-len(cols), len(cols)
    white = list(product(cols, range(h)))
    adj = {u: [] for u in white}
    flow = {}
    remaining = {}
    for x, y in white:
        for t in range(n):
            s = y+abs(x-t)
            if t not in cols and h <= s < n:
                v = t, s
                adj[x, y].append(v)
                flow.setdefault(v, {})[x, y] = 0
                remaining[v] = b

    def push(u, cap, seen):
        for v in adj[u]:
            if v in seen:
                continue
            seen.add(v)
            if remaining[v]:
                k = min(remaining[v], cap)
                flow[v][u] += k
                remaining[v] -= k
                return k
            for w, z in flow[v].items():
                if z and w != u:
                    k = push(w, min(z, cap), seen)
                    if k:
                        flow[v][w] -= k
                        flow[v][u] += k
                        return k
        return 0

    for u in white:
        cap = a
        while cap:
            c = push(u, cap, set())
            if not c:
                break
            cap -= c
    used = Counter()
    for (t, s), q in flow.items():
        check(sum(q.values()) <= b)
        for (x, y), f in q.items():
            check(0 <= f and x in cols and t not in cols and 0 <= t < n)
            check(0 <= y < h <= s < n and abs(t-x) == s-y)
            used[x, y] += f
    check(all(t <= a for t in used.values()))
    check(2*h*a*b-sum(used.values()) <= h*(total(n)-LOSS*(h-b)**2))


def packings():
    trials = 0
    for n in range(2, 16, 2):
        for c in range(n//2):
            for cols in combinations(range(n), c):
                pack(n, cols)
                trials += 1
    print('[CERTIFIED]', trials, 'independent weighted conflict packings')


def fail(fn, *args):
    try:
        fn(*args)
    except (ValueError, IndexError):
        return 1
    raise ValueError("bad input accepted")


def adversarial(p, raw, exe):
    text = other()[p.name+'.txt']
    lines = text.splitlines()
    sign = next(s for s in lines if ' plus ' in s)
    load = next(s for s in lines if ' f ' in s)
    tests = [
        '\n'.join(lines[1:]), text+lines[1]+'\n', text.replace(sign, '1 plus 0 0 -1'),
        text+'3 mean 12\n', text.replace(load, ''), text+'1 tilt 999\n',
        text+'0 swap 1 2 1 1 0 2\n', text+'0 bad 1 1\n', text+'1 x 2 48 2\n',
    ]
    bad = sum(fail(parse, p, s) for s in tests)
    D, ps = parse(p, text)
    job, tasks, unit = encode(p, D, ps)
    for s in ('0\n', job+'1\n', job[:len(job)//2], job.replace(' 0 ', ' -99 ', 1)):
        check(subprocess.run([exe], input=s, text=True, capture_output=True).returncode != 0)
        bad += 1
    for i in range(4):
        w = raw.splitlines()
        t = w[0].split()
        t[i] = str(10**30)
        w[0] = ' '.join(t)
        bad += fail(assess, p, limits(p, D, ps), tasks, unit, '\n'.join(w))
    print('[CERTIFIED] rejected', bad, 'bad prices, network inputs or outputs')


def main(exe, full):
    ps = coverage()
    atlas(ps)
    print('[CERTIFIED]', sum(bands(p) for p in ps), 'grid and carry samples')
    tiny(exe)
    if full:
        packings()
    head, *jobs = ROOT.joinpath('receipts.txt').read_text().split('@ ')
    check(not head and len(jobs) == len(ps))
    live = {'p0_1', 'm1_0', 'edge-2_1_1', 'thin111', 'n30_1', 'n102_2'}
    total_masks = total_cuts = live_cuts = checked = 0
    for p, job in zip(ps, jobs, strict=True):
        name, frozen = job.split('\n', 1)
        check(name == p.name)
        run = full or name in live
        m, c, gap, raw = panel(p, exe, None if run else frozen)
        check(raw == frozen)
        total_masks += m
        total_cuts += c
        live_cuts += c*int(run)
        checked += len(gap)
        if p.name == 'p0_1':
            adversarial(p, raw, exe)
        print('[CERTIFIED]', name, m, c, 'min gap', min(gap.values()),
              'replayed' if run else 'receipt', flush=True)
    print('[CERTIFIED]', total_masks, 'mask tasks,', total_cuts, 'cuts,', live_cuts,
          'recomputed,', checked, 'cubic inequalities, loss', LOSS)


if __name__ == '__main__':
    check(len(sys.argv) == 3 and sys.argv[2] in ('fast', 'verify'))
    main(sys.argv[1], sys.argv[2] == 'verify')
