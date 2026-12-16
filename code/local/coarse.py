"""[CERTIFIED] Axis gains for the one-sided pencil comparison of Section 3."""
from fractions import Fraction as F
from itertools import product


def require(p):
    if not p:
        raise ValueError("invalid local comparison")


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise ValueError("negative control accepted")


def ceiling(v):
    return -(-v//1)


def piece(n, axis, s, d, lo, hi, error):
    """Maximum axis gain, including error from the tilt and opposite axis.

    Lengths in units of the supplied side. The finite test uses half cells,
    so an even axis endpoint can split a column and odd pencil boundaries
    at a fixed centre cut the free coordinate at whole-cell edges.
    """
    row = (((0, n//2),), ((n//2, n),))
    col = (((0, n//4), (n//2, 3*n//4)), ((n//4, n//2), (3*n//4, n)))
    require(n%4==0 and 0<=lo<=hi<=n)
    knots = {lo,hi}
    terms = []
    for colour in (0,1):
        other = (row if axis else col)[colour]
        for xy,sums,diffs in product(other, s[colour], d[colour]):
            for x,t in product(xy,sums):
                knots.add(t-x)
            for x,t in product(xy,diffs):
                knots.add(x-t if axis else x+t)
            for x,t in product(sums,diffs):
                knots.add(F(x-t if axis else x+t,2))
            terms.append((colour,*xy,*sums,*diffs))
    def gain(z):
        v = [0,0]
        for colour,a,b,c,g,l,r in terms:
            i,j = (z+l,z+r) if axis else (z-r,z-l)
            v[colour] += max(0, min(b,g-z,j)-max(a,c-z,i))
        return v[0]-v[1]+max(n,2*sum(v))*error
    values = [gain(z) for z in knots if lo<=z<=hi]
    return max(values)/F(n),len(values)


def gains(N, x, l, m, p, q, spans, error):
    require(N<x<2*N and -N<l<m<0<p<q<N)
    s = (((0,x),), ((x,2*N),))
    d = (((-N,l),(m,p),(q,N)), ((l,m),(p,q)))
    margins = []
    count = 0
    for axis,lo,hi,payment in spans:
        value,size = piece(N,axis,s,d,lo,hi,error)
        count += size
        margins.append(-value-payment)
    return count,margins


def ranges(N, row, w, b):
    return [(0,row,F(3*N,4),0), (0,F(3*N,4),N,F(1,90)),
            (1,F(N,4)+w,F(N,2)-b,0), (1,F(3*N,4)+w,N,0)]


def finite(n,extra=0):
    require(512<=n<3400 and n%2==0)
    # In half cells, round to the largest white sets allowed by the
    # strict prefix bounds. Row and column arguments are odd.
    N = 2*n
    e = n//100
    error = F(e-1,n-2*e)
    a = F(n*e,n-2*e)
    v = ceiling(4*a+1)-1
    z = v+1+2*a
    x = 2*(n+v)+1
    l = 2*ceiling((z-n)/3)-1
    m = 2*((-z)//1)+1
    p = 2*ceiling((n+z)/3)-1
    q = 2*((F(3*n,4)-a)//1)+1
    i = n//2+n//28
    j = ceiling(F(3*n,4)-F(1,2))
    spans = [(0,2*i+1,2*j-1,0), (0,2*j+1,N-1,F(1,90))]
    spans += [(1,2*(5*n//16)-1,N//2-2*(n//8)-1,0), (1,2*(13*n//16)-1,N-1,0)]
    count,margins = gains(N,x,l,m,p,q,spans,error)
    require(min(margins)>=F(1,512)+extra)
    require(n*min(margins)>2)
    return count,min(margins)


def large(directed, extra=0):
    # Affine envelopes on a scale of 24. For the two directed budgets
    # monotonicity permits using the upper endpoint of each time slice.
    N = 24
    if directed:
        spans = ranges(N,13,F(N,15),F(2*N,15))
        side = 70000
        parts = 24
    else:
        spans = ranges(N,F(15*N,28),F(23*N,372),3)
        side = 3400
        parts = 1
    count = 0
    totals = [F(0)]*len(spans)
    for i in range(1,parts+1):
        if directed:
            error = max(F(1,133),F(parts+i,135*parts))
            t = N*(error+F(1,side))
        else:
            error,t = F(1,98),F(N,93)
        c,margin = gains(N,N+4*t,-8+2*t,-6*t,8+2*t,18-t,spans,error)
        count += c
        for j,v in enumerate(margin):
            totals[j] += v/parts
    if directed:
        require(min(totals)>F(1,420))
    require(min(totals)>=F(1,512)+extra+F(250,49*side))
    return count,min(totals)


if __name__=="__main__":
    records = [finite(n) for n in range(512,3400,2)]
    print("[CERTIFIED] finite axis intervals",len(records),"sides,",
          sum(c for c,_ in records),"knots, margin",min(x for _,x in records))
    print("[CERTIFIED] far-line gain greater than one for all 1,444 sides from 512 to 3398")
    for wide in (False,True):
        count,margin = large(wide)
        print("[CERTIFIED]", "directed" if wide else "uniform",
              "axis intervals",count,"knots, margin",margin)
        reject(large,wide,F(1,100))
    reject(finite,512,F(1,10))
    print("[CERTIFIED] three increased margins rejected")
