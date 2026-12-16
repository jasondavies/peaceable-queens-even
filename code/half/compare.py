"""[CERTIFIED] Check the polynomial envelope of every prescribed-price panel."""
from fractions import Fraction as F
from panels import other
from itertools import combinations_with_replacement, product
import subprocess
import sys

from domains import LOSS, check, coverage, total


def ref(j, m):
    return int(j < m or 3*m-4 <= j < 3*m or 3*m+4 <= j)


def integer(x):
    check(int(x) == x)
    return int(x)


def parse(p, raw):
    head, *lines = raw.splitlines()
    D = int(head)
    check(1 <= D <= 10000000)
    keys = {('lo',), ('hi',), ('mean',)}
    for j in range(4*p.m):
        keys.add(('f', j))
        for b in p.bands:
            keys.update((('x', b, j), ('y', b, j)))
        for c in (0, 1):
            keys.update((('plus', j, c), ('minus', j, c)))
    chambers = set(t for x in p.bands for t in p.chambers(x))
    prices = [{} for _ in p.dim]
    for line in lines:
        i, tag, *args, w = line.split()
        i, w = int(i), int(w)
        key = (tag, *map(int, args))
        if tag == 'swap':
            check(key[1:-1] in chambers and 0 <= key[-1] < 4*p.m)
        else:
            check(key in keys)
        check(i in p.dim and key not in prices[i] and 0 < abs(w) <= 16*D)
        if tag in ('plus', 'minus', 'lo', 'hi'):
            check(w > 0)
        prices[i][key] = w
    # The expected scalar mean charge is kept on the right in limits().
    for v, u in combinations_with_replacement(p.dim, 2):
        if v == u:
            continue
        for j in range(4*p.m):
            def drift(values):
                return ((p.f[v]-p.f[u])*values.get(('f', j), 0)
                        -sum((p.freq[v][x]-p.freq[u][x])*values.get((key, x, j), 0)
                             for x in p.bands for key in ('x', 'y')))
            check(drift(prices[v]) == drift(prices[u]))
    return D, prices


def forms(p, prices, D):
    # Rows multiply 1, population, and the orientation difference.
    m = p.m
    from math import lcm
    L = lcm(p.sub, *((D*t).denominator for t in p.price+p.factor))
    lo, hi = p.level
    size = 4*m
    limit = 1 << 35
    scale = L*D
    out = {}
    for v in p.dim:
        white = integer((p.factor[v]+p.price[v])*scale)
        black = integer((p.factor[v]-p.price[v])*scale)
        check(0 <= min(white, black) and max(white, black) <= limit)
        h = integer(L*(p.f[v]-6))
        q = [integer(L*t) for t in p.freq[v]]
        for x in p.bands:
            for sector in p.chambers(x):
                _, y, carry, borrow = sector
                b = [[0]*(size+1) for _ in range(3)]
                for (tag, *args), w in prices[v].items():
                    if tag in ('plus', 'minus', 'lo', 'hi'):
                        u = (-lo, 4) if tag in ('plus', 'lo') else (hi, -4)
                        for i, mult in zip((0, 2), u):
                            z = (L//4)*mult*w
                            if args:
                                j, c = args
                                b[i][j] += (2*c-1)*z
                                b[i][-1] += (1-c)*z
                            else:
                                b[i][-1] += z
                        continue
                    if tag == 'mean':
                        b[0][-1] += h*w
                        b[1][-1] += L*w
                        continue
                    j = args[-1]
                    if tag == 'f':
                        gain = h
                        b[1][j] += 2*w*L
                        b[1][-1] -= 2*w*L*ref(j, m)
                    elif tag in ('x', 'y'):
                        a = args[0]
                        gain = L*(a == (x if tag == 'x' else y))-q[a]
                    else:
                        a = tuple(args[:-1])
                        gain = L*(int(a == sector)-int(p.mate(a, j) == sector))
                    if gain:
                        b[0][j] += 2*w*gain
                        b[0][-1] -= 2*w*gain*ref(j, m)
                vals = sum(b, [])
                check(max(map(abs, vals)) <= limit)
                out[v, sector] = [carry, borrow, p.mask(y), white, black, *vals]
    return scale, out


def encode(p, D, prices):
    scale, rows = forms(p, prices, D)
    tasks = []
    tokens = []
    m = p.m
    combinations = list(combinations_with_replacement(p.dim, 2))
    group = 12//len(combinations)
    for x in p.bands:
        positions = p.positions(x)
        mask = p.mask(x)
        fixed = wanted = 0
        if x in p.pins:
            j, c = p.pins[x]
            fixed = 1 << j
            wanted = c << j
            check(mask & fixed)
        cases = list(product(p.dim, p.chambers(x)))
        for start in range(0, len(positions), group):
            keys = list(product(positions[start:start+group], combinations))
            tokens.extend([m, mask, len(cases), len(keys), fixed, wanted, -1])
            tasks.append((x, len(cases), keys, mask, fixed, wanted))
            sums = [0]*len(keys)
            for v, s in cases:
                tokens.extend(rows[v, s])
                for i, ((z, _), (u, r)) in enumerate(keys):
                    w = 0
                    if v in (u, r):
                        a = r if v == u else u
                        w = integer(p.width*p.freq[a][s[1]])*p.share(s, z)
                    tokens.append(w)
                    sums[i] += w
            check(sums == [4*p.width*(1+int(u != r)) for _, (u, r) in keys])
    return ' '.join(map(str, [len(tasks), *tokens]))+'\n', tasks, 4*p.width*scale


def limits(p, D, prices):
    out = {tag: F(0) for tag in combinations_with_replacement(p.dim, 3)}
    for i, j, k in product(p.dim, repeat=3):
        value = p.factor[i]*p.limit(j, k)
        value += F(prices[i].get(('mean',), 0), D)*(p.f[i]-p.f[j])
        out[tuple(sorted((i, j, k)))] += value
    return out


def assess(p, margin, tasks, denom, raw):
    checks = calls = 0
    for line, item in zip(raw.splitlines(), tasks, strict=True):
        x, cases, keys, mask, fixed, wanted = item
        words, cuts, *results = map(int, line.split())
        check(words == (1 << (mask ^ fixed).bit_count()) and cuts == words*cases)
        checks += words
        calls += cuts
        for key, val, word in zip(keys, results[::2], results[1::2], strict=True):
            check(0 <= word and word & ~mask == 0 and word & fixed == wanted)
            (_, t), indices = key
            for j in p.dim:
                i = tuple(sorted((*indices, j)))
                margin[i] -= p.freq[j][x]*F(t*val, 4*denom)
    check(min(margin.values()) >= 0)
    return checks, calls


def panel(p, exe, direct=None):
    data = other()[p.name+'.txt']
    D, prices = parse(p, data)
    job, tasks, unit = encode(p, D, prices)
    if direct is None:
        raw = subprocess.check_output([exe], text=True, input=job)
    else:
        raw = direct
    margin = limits(p, D, prices)
    m, c = assess(p, margin, tasks, unit, raw)
    return m, c, margin, raw


def tiny(exe):
    counts = tests = 0
    rate = F(1)
    for n in range(2, 16, 2):
        h = n//2
        w = max(12, n)
        mask = ((1 << n)-1) << ((w-n)//2)
        for j in range(1, h+1):
            data = [1, w, mask, 1, 1, 0, 0, h-j, 0, 0, mask, h+j, h-j]
            data.extend([0]*(3*(4*w+1)))
            data.append(1)
            raw = subprocess.check_output([exe], text=True, input=' '.join(map(str, data)))
            a, b, val, r = map(int, raw.split())
            from math import comb
            check(a == b == comb(n, h-j) and r.bit_count() == h-j and r & ~mask == 0)
            rate = min(rate, F(total(n)*h-val, h*j*j))
            counts += a
            tests += 1
    check(rate >= LOSS)
    print('[CERTIFIED] tiny', tests, 'count classes,', counts, 'masks, minimum loss ratio', rate)


if __name__ == '__main__':
    for p in coverage():
        m, c, gap, raw = panel(p, sys.argv[1])
        print(p.name, m, c, min(gap.values()), flush=True)
