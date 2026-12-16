"""[CERTIFIED] Integer observations for a trimmed or extended tile."""
from fractions import Fraction as F
from itertools import product
from math import comb
import subprocess
import sys

from panels import balanced


def check(ok):
    if not ok:
        raise ValueError("invalid panel")


def chambers(a):
    """Each possible carry pair in the product of two bands."""
    for x, y in product(range(2*a+1), repeat=2):
        for h in ((0, 1) if x+y == 2*a else (int(x+y > 2*a),)):
            for l in ((0, 1) if x == y else (int(x < y),)):
                yield x, y, h, l


def dual(p, j, n, a):
    x, y, h, l = p
    if j < 2*n:
        return y, x, h, 1-l
    return 2*a-y, 2*a-x, 1-h, l


def ref(j, n):
    if j < 2*n:
        return int(j < n)
    return int(3*n-4 <= j < 3*n or 3*n+4 <= j)


def frequency(b, e, a):
    return (2*a)*(1-e) if b == a else e


def support(b, d):
    if d > 0:
        return 4095 - (b < d) - 2048*(b > d)
    return 16383 - (b <= -d) - 8192*(b >= -d)


def positions(x, a):
    return (0, 1, 2) if x == a else (1,)


def dist(p, t, a):
    """Twice the conditional share of one chamber within its y band."""
    x, y, h, l = p
    if x == y == a:
        return int(h == l) if t == 1 else 2*int(h == t//2 and l != h)
    return 1 if x == y or x+y == 2*a else 2


def read(data, d, left, right, fixed=0):
    head, *lines = data.splitlines()
    a = abs(d)
    n = 12 if d > 0 else 14
    k = fixed or 2*a
    dd, kk, deficit, lo, hi, D = map(int, head.split())
    check((dd, kk, deficit, lo, hi) == (d, k, 0, left, right))
    check(1 <= D <= 10000000)
    reg = set(grid(fixed) if fixed else chambers(a))
    keys = set()
    for j in range(4*n):
        keys.add(('f', j))
        for b in range(k if fixed else k+1):
            keys.update({('x', b, j), ('y', b, j)})
        for p in reg:
            keys.add(('swap', *p, j))
        for z in (0, 1):
            keys.update({('plus', j, z), ('minus', j, z)})
    keys.update({('mean',), ('lo',), ('hi',), ('tilt',)})
    prices = [{}, {}]
    for line in lines:
        e, name, *v, w = line.split()
        e, w = int(e), int(w)
        key = (name, *map(int, v))
        check(e in (0, 1) and key in keys and key not in prices[e])
        check(0 < abs(w) <= 10*D)
        if name in ('lo', 'hi', 'plus', 'minus'):
            check(w > 0)
        if name == 'tilt':
            check(abs(w) <= D)
        prices[e][key] = w
    if fixed:
        check(not prices[1] and ('tilt',) not in prices[0])
        return prices, D
    if d == 3 and left == 3:
        check(all(('tilt',) not in p for p in prices))
    # Mixed coefficient in the mean times the affine pencil price.
    check(prices[0].get(('mean',), 0) == prices[1].get(('mean',), 0))
    for j in range(4*n):
        def drift(P):
            return (d*P.get(('f', j), 0)
                    - sum((frequency(b, 1, a)-frequency(b, 0, a))*P.get((s, b, j), 0)
                          for b in range(k+1) for s in ('x', 'y')))
        check(drift(prices[0]) == drift(prices[1]))
    return prices, D


def objective(table, e, p, d, lo, hi, D, fixed=0):
    a = abs(d)
    k = fixed or 2*a
    n = 12 if d > 0 else 14
    x, y, _, _ = p
    size = 4*n
    b = [[0]*(size+1) for _ in range(3)]
    mult = 4*k
    tilt = 0
    for (name, *args), price in table.items():
        if name == 'tilt':
            tilt = price
            continue
        if name in ('plus', 'minus', 'lo', 'hi'):
            sign = (-lo, 4) if name in ('plus', 'lo') else (hi, -4)
            for i, z in zip((0, 2), sign):
                v = k*z*price
                if not args:
                    b[i][-1] += v
                else:
                    j, colour = args
                    b[i][j] += (2*colour-1)*v
                    b[i][-1] += (1-colour)*v
            continue
        if name in ('mean', 'f'):
            const = -6*k+(d if fixed else e*d)
            ones = k
        elif name in ('x', 'y'):
            slot, j = args
            band = x if name == 'x' else y
            const, ones = k*(slot == band)-(1 if fixed else frequency(slot, e, a)), 0
        else:
            check(name == 'swap')
            j = args[-1]
            r = tuple(args[:-1])
            mate = gridmate(r, j, fixed) if fixed else dual(r, j, n, a)
            const, ones = k*(int(p == r)-int(p == mate)), 0
        for i, factor in enumerate((const, ones)):
            v = factor*4*price
            if name == 'mean':
                b[i][-1] += v
            else:
                j = args[-1]
                b[i][j] += 2*v
                b[i][-1] -= 2*ref(j, n)*v
    active = cellmask(y, d, fixed) if fixed else support(y, d)
    return [p[2], p[3], active, (D+tilt)*mult, (D-tilt)*mult, *sum(b, [])]


def tasks(prices, d, lo, hi, D, pins=None):
    a = abs(d)
    k = 2*a
    n = 12 if d > 0 else 14
    out = [k+1]
    sizes = []
    for x in range(k+1):
        panels = [p for p in chambers(a) if p[0] == x]
        q = list(product(range(3), positions(x, a)))
        fixed = wanted = 0
        if pins is not None:
            if x == 1:
                fixed, wanted = 8, 8*pins[0]
            if x == 5:
                fixed, wanted = 256, 256*pins[1]
        out.extend((n, support(x, d), 2*len(panels), len(q), fixed, wanted, -1))
        sizes.append((1 << (support(x, d) ^ fixed).bit_count(), 2*len(panels), q))
        sums = [0]*len(q)
        for e, p in product(range(2), panels):
            out.extend(objective(prices[e], e, p, d, lo, hi, D))
            for i, (s, t) in enumerate(q):
                count = (dist(p, t, a)*frequency(p[1], s-e, a)
                         if s-e in (0, 1) else 0)
                sums[i] += count
                out.append(count)
        check(sums == [2*k*comb(2, s) for s, t in q])
    return ' '.join(map(str, out))+'\n', sizes


def result(d, D, sizes, raw):
    a = abs(d)
    k = 2*a
    lines = raw.splitlines()
    coeffs = [0]*4
    total = cuts = 0
    for x, (line, pack) in enumerate(zip(lines, sizes, strict=True)):
        masks, count, pairs = pack
        m, c, *ans = map(int, line.split())
        check((m, c) == (masks, masks*count))
        total += m
        cuts += c
        for (s, t), v, r in zip(pairs, ans[::2], ans[1::2], strict=True):
            check(r >= 0 and r & ~support(x, d) == 0)
            for e in (0, 1):
                coeffs[s+e] += (frequency(x, e, a)*(comb(2, t) if x == a else 4)*v)
    scale = (4*k*D)*(2*k)*(4*k)
    # Unnormalized coefficients for degree three.
    gap = []
    extra = 2*(7*d*d//12+1)
    for i, h in enumerate(coeffs):
        target = (comb(3, i)*42*k*k - comb(2, max(0, i-1))*14*d*k*(i >= 1)
                  + extra*(i >= 2))
        g = F(target, k*k)-F(h, scale)
        check(g >= 0 if i < 2 else g > 0)
        gap.append(g)
    return total, cuts, gap



def grid(k):
    for x, y in product(range(k), repeat=2):
        for h in ((0, 1) if x+y == k-1 else (int(x+y >= k),)):
            for l in ((0, 1) if x == y else (int(x < y),)):
                yield x, y, h, l


def gridmate(p, j, k):
    x, y, h, l = p
    if j < 24:
        return y, x, h, 1-l
    return k-1-y, k-1-x, 1-h, l


def cellmask(x, d, k):
    return sum(1 << i for i in range(12) if d <= x+k*i < 12*k-d)


def small(n, lo, hi, exe):
    k = (n+11)//12
    d = 6*k-n//2
    prices, D = read(balanced()[f'n{n}-{lo}.txt'], d, lo, hi, k)
    out = [k]
    for x in range(k):
        rows = [p for p in grid(k) if p[0] == x]
        out.extend((12, cellmask(x, d, k), len(rows), 1, 0, 0, -1))
        total = 0
        for p in rows:
            y = p[1]
            w = 4 >> (int(x == y)+int(x+y == k-1))
            out.extend(objective(prices[0], 0, p, d, lo, hi, D, k))
            out.append(w)
            total += w
        check(total == 4*k)
    raw = subprocess.check_output([exe], text=True, input=' '.join(map(str, out))+'\n')
    masks = cuts = val = 0
    for x, line in zip(range(k), raw.splitlines(), strict=True):
        m, c, v, r = map(int, line.split())
        mask = cellmask(x, d, k)
        check(m == (1 << mask.bit_count()) and r >= 0 and r & ~mask == 0)
        check(c == m*sum(p[0] == x for p in grid(k)))
        val += v
        masks += m
        cuts += c
    bound = F(val, 16*k*D)
    allowance = (7*n*n+12)//24+1-bound
    check(allowance > 0)
    print('[CERTIFIED] n', n, lo, masks, 'masks', cuts, 'cuts, gap', allowance)
    return masks, cuts


def tiny(n, exe):
    # One observation of the whole board with fixed row count.
    w = max(12, n)
    rows = ((1 << n)-1) << ((w-n)//2)
    query = [1, w, rows, 1, 1, 0, 0, n//2, 0, 0, rows, 1, 1]
    query.extend([0]*(3*(4*w+1)))
    query.append(1)
    raw = subprocess.check_output([exe], text=True, input=' '.join(map(str, query))+'\n')
    m, c, v, r = map(int, raw.split())
    check(m == c == comb(n, n//2) and r.bit_count() == n//2 and r & ~rows == 0)
    check(v == (7*n*n+12)//24)
    print('[CERTIFIED] n', n, m, 'whole balanced masks, maximum', v)
    return m, c


def families():
    for d in (1, -1, 2, -2, 3):
        yield d, 0, 3, 'lo', None
        if d != 3:
            yield d, 3, 4, 'hi', None
            continue
        for i, j in product((0, 1), repeat=2):
            yield d, 3, 4, f'hi{i}{j}', (i, j)


def main(exe):
    masks = flows = 0
    for n in range(2, 16, 2):
        m, c = tiny(n, exe)
        masks += m
        flows += c
    for n in (16, 18, 20, 28, 30, 32, 40, 42, 54):
        for lo, hi in ((0, 3), (3, 4)):
            m, c = small(n, lo, hi, exe)
            masks += m
            flows += c
    for d, lo, hi, sign, pins in families():
        text = balanced()[f'{d}-{sign}.txt']
        P, D = read(text, d, lo, hi)
        job, sizes = tasks(P, d, lo, hi, D, pins)
        raw = subprocess.check_output([exe], text=True, input=job)
        m, c, gaps = result(d, D, sizes, raw)
        print('[CERTIFIED] d', d, sign, m, 'masks', c, 'cuts, gaps', *gaps, flush=True)
        masks += m
        flows += c
    print('[CERTIFIED] total', masks, 'masks', flows, 'cuts')


if __name__ == '__main__':
    main(sys.argv[1])
