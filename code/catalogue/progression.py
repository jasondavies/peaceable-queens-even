"""Integer-valued polynomials in u = k - START, for all u >= 0.

Store a + b*u + c*u*(u-1)/2. Keep constants as ordinary integers.
An order comparison is allowed only if the order cannot change on this ray.
"""
from functools import total_ordering

START = 57


def require(condition):
    if not condition:
        raise ValueError("invalid comparison")


@total_ordering
class Polynomial:
    __slots__ = ("a", "b", "c")

    def __new__(cls, a, b, c=0):
        if not (b or c):
            return a
        x = super().__new__(cls)
        x.a, x.b, x.c = a, b, c
        return x

    def __hash__(x):
        return hash((x.a, x.b, x.c))

    def __eq__(x, y):
        return isinstance(y, Polynomial) and (x.a,x.b,x.c)==(y.a,y.b,y.c)

    def __lt__(x, y):
        z = x-y
        if isinstance(z, int):
            return z<0
        require(z.c==0 and z.a*z.b>0)
        return z.a<0

    def __neg__(x):
        return Polynomial(-x.a, -x.b, -x.c)

    def __add__(x, y):
        if isinstance(y, int):
            return Polynomial(x.a+y, x.b, x.c)
        return Polynomial(x.a+y.a, x.b+y.b, x.c+y.c)

    __radd__ = __add__

    def __sub__(x, y):
        if isinstance(y, int):
            return Polynomial(x.a-y, x.b, x.c)
        return Polynomial(x.a-y.a, x.b-y.b, x.c-y.c)

    def __rsub__(x, y):
        return Polynomial(y-x.a, -x.b, -x.c)

    def __mul__(x, y):
        if isinstance(y, int):
            return Polynomial(x.a*y, x.b*y, x.c*y)
        require(x.c==y.c==0)
        return Polynomial(x.a*y.a, x.a*y.b+x.b*y.a+x.b*y.b, 2*x.b*y.b)

    __rmul__ = __mul__

    def __mod__(x, d):
        require(isinstance(d, int) and d>0 and x.b%d==x.c%d==0)
        return x.a%d

    def __floordiv__(x, d):
        r = x%d
        return Polynomial((x.a-r)//d, x.b//d, x.c//d)


K = Polynomial(START, 1)


def affine(x):
    """Return slope and intercept in k after checking the quadratic term."""
    if isinstance(x, int):
        return 0, x
    require(x.c==0)
    return x.b, x.a-START*x.b


def ordered(endpoints):
    """Adjacent distinct endpoint polynomials must stay strictly ordered."""
    values = sorted(set(endpoints))
    require(all(a<b for a,b in zip(values,values[1:])))
    return values


def span(a, b):
    width = b-a
    require(isinstance(width, int) and width>=0)
    return [a+i for i in range(width)]
