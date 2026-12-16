"""[CERTIFIED] Two completions and the equal-army construction on even sides."""
from sys import argv

from classify import quadrant
from progression import Polynomial, require


def cuts(n, i):
    h = n//2
    t = n//3
    a = n//4
    if i and n % 12:
        if n % 12 == 6:
            return a, h-1, n-1-a, h, n-1, 1-t, int(i < 0), t+1
        v = a, h, n-a, h, n, -t, 0, t+1
        return v if i > 0 else reverse(n, v)
    return a, h, n-a, h, n, -t, 0, t


def reverse(n, v):
    a, b, c, h, s, d, e, f = v
    return n-c, n-b, n-a, n-h, 2*n-1-s, 1-f, 1-e, 1-d


def count(v):
    a, b, c, h, s, d, e, f = v
    ans = 0
    for x, sx in ((0, 1), (a, -1), (b, 1), (c, -1)):
        for y, sy in ((0, 1), (h, -1)):
            for g, sg in ((d, 1), (e, -1), (f, 1)):
                ans += sx*sy*sg*quadrant(s-1-x-y,g-1+x-y)
    return ans


def direct(n, v):
    a, b, c, h, s, d, e, f = v
    return sum(1 for x in range(n) for y in range(h)
               if (x < a or b <= x < c) and x+y < s and (y-x < d or e <= y-x < f))


def witness(n, i, literal=False):
    v = cuts(n, i)
    a, b, c, h, s, d, e, f = v
    require(0 <= a <= b <= c <= n and h*2 == n and a+c-b == h and d <= e <= f)
    turn = reverse(n, v)
    require(reverse(n, turn) == v)
    w, z = count(v), count(turn)
    if literal:
        require((w, z) == (direct(n, v), direct(n, turn)))
    if i == 0:
        require(min(w, z) == 7*n*n//48)
    else:
        require(w+z == (7*n*n+12)//24 and i*(w-z) >= 0)
    return w, z


def proof(full):
    cases = 24 if full else 3
    for r in range(2, 13, 2):
        for i in (-1, 0, 1):
            # A polynomial comparison for all k=3+u, u nonnegative.
            witness(r+12*Polynomial(3,1), i)
            for k in range(cases):
                witness(r+12*k, i, literal=True)
    print('[CERTIFIED] 864 quadrant pieces, 6 progressions, three constructions each')
    print('[CERTIFIED]', 18*cases, 'direct recounts of both colours')


if __name__ == '__main__':
    proof(argv[1] == 'verify')
