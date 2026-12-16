"""[CERTIFIED] Sanity checks and independent small conflict packings."""
import subprocess
import sys
from collections import Counter
from itertools import combinations, product
from panels import balanced
from bounds import check, chambers, dist, dual, families, positions, read, result, tasks


def fail(fn, *args):
    try:
        fn(*args)
    except (ValueError, IndexError):
        return 1
    raise ValueError("bad input accepted")


def tamper(exe):
    a = balanced()['1-hi.txt']
    lines = a.splitlines()
    sign = next(s for s in lines if ' plus ' in s)
    load = next(s for s in lines if ' f ' in s)
    tests = [
        '\n'.join(lines[1:]), a+lines[1]+'\n', a.replace(sign, '1 plus 0 0 -1'),
        a+'2 mean 12\n', a.replace(load, ''), a+'1 tilt 99000000\n',
        a+'0 swap 2 2 0 1 3 5\n', a+'0 unseen 1 1\n', a+'1 x 2 48 2\n',
    ]
    bad = sum(fail(read, s, 1, 3, 4) for s in tests)
    P, D = read(a, 1, 3, 4)
    job, sizes = tasks(P, 1, 3, 4, D)
    for s in ('0\n', job+'1\n', job[:len(job)//2], job.replace(' 0 ', ' -99 ', 1)):
        check(subprocess.run([exe], input=s, text=True, capture_output=True).returncode != 0)
        bad += 1
    raw = subprocess.check_output([exe], text=True, input=job)
    for i in (0, 1, 2, 3):
        w = raw.splitlines()
        t = w[0].split()
        t[i] = str(10**30)
        w[0] = ' '.join(t)
        bad += fail(result, 1, D, sizes, '\n'.join(w))
    print('[CERTIFIED] rejected', bad, 'bad panels, network inputs or outputs')


def observation_checks():
    # Exact integration with one jitter pair in the interior of each triangle.
    jitters = [(1, 2), (2, 1), (4, 3), (3, 4)]
    trials = 0
    for a in (1, 2, 3):
        for k in range(2*a, 2*a+10):
            def band(x):
                return x if x < a else a if x < k-a else x+2*a+1-k
            counts = Counter()
            for x, y, (u, v) in product(range(k), range(k), jitters):
                h = int(5*(x+y)+u+v >= 5*k)
                l = int(5*x+u < 5*y+v)
                check((x+y+int(u+v > 5)) % k-int(u+v > 5) == x+y-h*k)
                check((x-y-int(u < v)) % k+int(u < v) == x-y+l*k)
                counts[band(x), band(y), h, l] += 1
                trials += 1
            check(set(counts) <= set(chambers(a)))
            for p in chambers(a):
                for j in (0, 24):
                    check(counts[p] == counts[dual(p, j, 12, a)])
                x, y = p[:2]
                weights = [1, 2, 1] if x == a else [4]
                expected = sum(w*dist(p, t, a)
                               for w, t in zip(weights, positions(x, a), strict=True))
                area = (k-2*a if x == a else 1)*(k-2*a if y == a else 1)
                check(expected*area == 2*counts[p])
    check(len(list(families())) == 13)
    print('[CERTIFIED]', trials, 'jitter and chamber checks')


def packing(n, cols):
    h = n//2
    edges = {}
    for x, y in product(cols, range(h)):
        adj = []
        for t in range(n):
            b = y+abs(t-x)
            if t not in cols and h <= b < n:
                adj.append((t, b))
        edges[x, y] = adj
    match = {}

    def grow(u, seen):
        for v in edges[u]:
            if v not in seen:
                seen.add(v)
                if v not in match or grow(match[v], seen):
                    match[v] = u
                    return True
        return False

    for u in edges:
        grow(u, set())
    check(len(set(match.values())) == len(match))
    for v, u in match.items():
        check(v in edges[u])
    check(n*h-len(match) <= (7*n*n+12)//24)


def small_packing():
    trials = 0
    for n in range(2, 16, 2):
        for cols in combinations(range(n), n//2):
            packing(n, frozenset(cols))
            trials += 1
    print('[CERTIFIED]', trials, 'additional direct conflict packings')


if __name__ == '__main__':
    tamper(sys.argv[1])
    observation_checks()
    if sys.argv[2] == 'verify':
        small_packing()
