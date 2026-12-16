"""[CERTIFIED] Displacement bounds, window costs and eligible lengths."""
from fractions import Fraction as F
from itertools import product
from classify import FORM, SYMBOLIC_FROM, form
from progression import K, START, affine, require


def minor(a, i, j):
    return tuple(r[:j]+r[j+1:] for r in a[:i]+a[i+1:])


def det(a):
    if not a:
        return 1
    return sum((-1)**j*x*det(minor(a, 0, j)) for j, x in enumerate(a[0]))


def matrix(form=FORM):
    require(tuple(zip(*form, strict=True)) == form)
    require(all(det(tuple(r[:i] for r in form[:i])) > 0 for i in range(1, 5)))
    diagonal = tuple(F(det(minor(form, i, i)), det(form)) for i in range(4))
    require(diagonal == (F(19, 12), F(5, 4), F(55, 12), F(5, 4)))
    # h,b are integral, a,c lie on the half grid.
    for c,r in zip(diagonal,(8,F(13,2),13,F(13,2)),strict=True):
        require(F(805,24)*c < r*r)
    require(F(805,24)*F(3,2)<8**2)
    print("[CERTIFIED] inverse diagonal", *diagonal, "coordinate radii 7 6 12 6")


def short_vectors():
    # For 100 <= n < 300, twice the displacement has l1 norm <= 4.
    # Test every parity-compatible vector with Q < 4.
    vectors = []
    for x in product(range(-4,5),repeat=4):
        h,a,b,c = x
        if h%2 or b%2 or (a-c)%2 or sum(map(abs,x))>4:
            continue
        if form(x)<16:
            require(h+a-b+c==0)
            vectors.append(x)
    require(vectors==[(0,-1,-2,-1),(0,0,0,0),(0,1,2,1)])
    print("[CERTIFIED] three short displacements, all with J = 0")


def sections():
    # Use side 96, with twice-centre coordinates on the crossing cells.
    def hits(family, argument, want):
        h = 0
        for t in range(1, 192, 2):
            y, x = ((argument, t), (t, argument), (argument-t, t), (t+argument, t))[family]
            if 0 <= y <= 192 and 0 <= x <= 192:
                bit = y < 96, x < 48 or 96 <= x < 144, x+y < 192, y-x < -64 or 0 < y-x < 64
                h += int(all(b == want for f, b in enumerate(bit) if f != family))
        return h

    lengths = []
    for i, x in product(range(2), range(24)):
        white = x < 12 if i == 0 else x < 6 or 12 <= x < 18
        for j in (x, x+1):
            lengths.append(hits(i, 8*j, white))
    for i, c in ((2, 192), (3, -64), (3, 0), (3, 64)):
        for w in (False, True):
            lengths.append(hits(i, c, w))
    require(len(lengths) == 104 and min(lengths) == 8)
    # On each eligible line only one side of any cut can be lost.
    axis = 3*5+4*9
    pencil = 3*5+9+3*5+2*5
    require(F(SYMBOLIC_FROM, 12)-max(axis,pencil) > 1)
    print("[CERTIFIED] eligible section endpoints", len(lengths), "minimum 1/12")


def bounds():
    n = SYMBOLIC_FROM
    p = F(24, 49)
    require(max(F(7*r*r % 48+18, 48) for r in range(0, 12, 2)) == F(23, 24))
    require(2*p > F(23, 24))
    require(n//12==START==57 and n>=694 and START>53)
    require(F(n,76)-F(n,98)>2)
    require(F(7+12+12+12,6)<8)
    require(F(2*7,98*p)<F(1,3))
    require(2-3*F(1,3)>=1)
    # Reject each kind of invalid operation in the progression arithmetic.
    for bad in (lambda: K < START+2, lambda: K//2, lambda: K%2,
                lambda: K*K*K, lambda: K*K < 1, lambda: affine(K*K)):
        try:
            bad()
        except ValueError:
            continue
        raise ValueError("invalid progression accepted")
    require(affine(K*(K-1)-2*(K*(K-1)//2))==(0,0))
    require(affine((6*K-7)//3)==(2,-3))
    require((7*(12*K+10)*(12*K+10))%48==28)
    # All test cells around a division have both axes of its intended colour.
    require(F(n,3)+12+F(n,12)+2<F(n,2)-20)
    require(F(n,3)-12 > F(n,4)+20)
    require(F(n,2)-F(n,12)-12 > F(n,3)+20)
    print("[CERTIFIED] catalogue from",n,"fixed order at",START,"outer shifts < 1/3")
    print("[CERTIFIED] rounding allowance 23/24, directed window loss greater than 23/24")


if __name__ == "__main__":
    matrix()
    short_vectors()
    sections()
    bounds()
    try:
        matrix(tuple((x+int(i == 0), *r) for i, (x, *r) in enumerate(FORM)))
    except ValueError:
        print("[CERTIFIED] rejected changed quadratic form")
    else:
        raise ValueError("negative test")
