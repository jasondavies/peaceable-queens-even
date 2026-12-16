"""[CERTIFIED] Exact polynomial interpolation, guards, forms and final constants."""
from fractions import Fraction as F
from itertools import product
from coarse import require, reject

HALF, THIRD, FOURTH, D = F(1,2), F(1,3), F(1,4), F(1,100)
N = ((9,4,1,4),(4,20,-12,8),(1,-12,13,-12),(4,8,-12,20))
J0, M0, V0 = (1,1,-1,1), (1,0,-1,0), (0,1,0,-1)
RADII = (F(1,28),F(1,16),F(1,8),F(1,16))
CENTRES = (HALF,FOURTH,HALF,3*FOURTH)
HL,AL,BL,CL = (x-w for x,w in zip(CENTRES,RADII,strict=True))
HR,AR,BR,CR = (x+w for x,w in zip(CENTRES,RADII,strict=True))


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def quadratic(x,mat):
    return dot(x,[dot(x,row) for row in mat])


def remove(mat,i,j):
    return [row[:j]+row[j+1:] for row in mat[:i]+mat[i+1:]]


def det(mat):
    if not mat:
        return 1
    return sum((-1)**j*x*det(remove(mat,0,j)) for j,x in enumerate(mat[0]))


def positive(mat):
    require(len(mat)==4 and all(tuple(r)==s for r,s in zip(mat,zip(*mat),strict=True)))
    minors = [det([r[:k] for r in mat[:k]]) for k in range(1,5)]
    require(min(minors)>0)
    return minors


def forms():
    aux = [[x+8*(J0[i]*M0[j]+M0[i]*J0[j]) for j,x in enumerate(row)]
           for i,row in enumerate(N)]
    print("[CERTIFIED] leading principal minors",positive(N),positive(aux))
    inv = [[F((-1)**(i+j)*det(remove(N,j,i)),det(N)) for j in range(4)] for i in range(4)]
    for i,j in product(range(4),repeat=2):
        require(dot(N[i],inv[j])==int(i==j))
    factors = [quadratic(x,inv) for x in (J0,V0)]
    factors.append(max(quadratic(x,inv) for x in product((-1,1),repeat=4)))
    require(factors==[F(3,2),F(1,6),F(185,6)])
    require(4*factors[0]*factors[1]==1)
    print("[CERTIFIED] inverse form bounds",*factors)


def reflected(z):
    h,a,b,c = z
    return -h,-c,-b,-a


def data(z):
    h,a,b,c = z
    H,A,B,C = (x+y for x,y in zip(CENTRES,z,strict=True))
    J,Z,m = h+a-b+c,1+2*a-2*c,h-b
    v = (-h+2*a+b+2*c)*F(1,6)
    K,t,u,l,n = 1+v,2*THIRD+v,THIRD+v,-THIRD-v,THIRD-v
    p = HALF-F(J,Z)
    e = F(4*J*(a-c),3*Z*(1-p))
    return H,A,B,C,m,J,Z,v,K,t,u,l,n,p,e


def polynomial(z):
    H,A,B,C,m,_,_,_,K,t,_,l,n,_,_ = data(z)
    return (A*(n-m)-HALF*(A+n-H)**2+
            (t-B)*((t+B)*HALF+l)+(C-t)*(K-(t+C)*HALF))


def identities(z,mat=N):
    h,a,b,c = z
    H,A,B,C,m,J,Z,_,_,t,u,l,n,p,e = data(z)
    q = 1-p
    # Multiplication by Z eliminates denominators in all the identities below.
    # Only (1-p)e occurs, never e alone.
    require(Z*(p*(A+1-C)-(1-C-m*HALF))==0)
    require(Z*(p*(C-t)-q*(u+e-A))==0)
    require(Z*(p*(H-n)-q*(B-u-e))==J*(-h-b+2*(a-c)))
    require(Z*(p*(t-B)-q*(1-H+l))==J*(h+b+2*THIRD*(a-c)))
    require(Z*(p*polynomial(z)+q*polynomial(reflected(z))-m*m*FOURTH
               -F(7,48)+F(quadratic(z,mat),24))==J*(a-c)*(a+c-2*THIRD*(b+h)))


def vertices():
    for i,sgn in product(range(4),(-1,1)):
        yield tuple(D*sgn*int(i==j) for j in range(4))


def guards(z):
    # Strict inequalities at all vertices of the displacement polytope.
    # The independent parameter E ranges over a separate closed interval.
    h,a,b,c = z
    H,A,B,C,m,J,Z,v,K,t,u,l,n,_,_ = data(z)
    require(abs(J)<=D and abs(m)<=D and 1-2*D<=Z<=1+2*D and abs(v)<=F(1,300))
    require(abs(h+v)<=5*F(D,6) and abs(a+c-2*THIRD*(b+h))<=D)
    require(abs(-h-b+2*(a-c))<=2*D and abs(h+b+2*THIRD*(a-c))<=D)
    s0,s1,r,g0,g1 = F(23,24),F(25,24),F(1,16),F(5,16),F(17,48)
    require(s0<K<s1 and -g1<l<-g0 and -r<m<r and g0<n<g1)
    require(HL<H<HR and AL<A<AR<BL<B<BR<t<CL<C<CR)
    require(0<H-n<A and abs(m)<A and 0<B+l<t+l<H and 0<K-C<K-t<H)
    require(A+H<K and H-B==m and K-2*t==l and K-2*u==n)
    require(0<A+m<A+n and m<n and -AL>l)
    for E in (-F(1,3600),F(1,3600)):
        u1 = u+E
        require(AR<u1<BL and H<K-u1<1 and H<u1+n<1 and u1+m<H)
        # Row and column derivatives.
        for x in (HL,HR):
            require(0<x-n<A<x-m<t<x-l<1)
            require(x-n<u1<x-m and x-l>C and x+t>K and x+u1<K)
        for y in (AL,AR):
            require(y+l<0<y+m<H<y+n<1 and H<K-y<1)
        for y in (BL,BR):
            require(0<y+l<H<y+n<1 and 0<y+m<1)
        for y in (CL,CR):
            require(0<y+l<H<y+m<1<y+n and 0<K-y<H)
        require(HL-AR>m and HR+AR<K and HR-CL<m and HL+CL>K)
        require(AL+n>H and HR-n<A and CL-l>H and HL-l>C)
        # Sum, middle and both outer bands. Include both choices of a shift
        # on the reflected side by using the full E interval in these tests.
        require(0<s0-CR<s1-t<HL and HR<s0-u1<s1-AL<1)
        require(AR+r<HL and CL-r>HR and HR+r<t and HL-r>u1)
        require(r<AL and 1-r>CR and 0<BL-r<BR+r<1)
        require(g1<HL and HR-g0<A and u1+g0>HR and BR+g1<1 and 1-g0<=CL)
        require(1-g1>HR and HL+g0>C and t-g0<HL and BL-g1>0 and g0>=AR)
        require(g0>0 and n-(H-AL)>=F(1,80) and (H-CR)-l>=F(1,80))


def constants():
    p0,Z = F(24,49),1-2*D
    require(HALF-F(D,Z)==p0 and 2*F(D,Z)==F(1,49))
    require(F(4*D**2,3*Z*p0)<=F(1,3600))
    require(p0*(F(1,80)-D)>F(2*D**2,Z))
    require(2*71**2>=100**2 and 2*F(D,Z)+1==F(1,Z))


def verify():
    forms()
    for indices in product((-1,0,1,2),repeat=4):
        identities(tuple(F(x,1000) for x in indices))
    for z in vertices():
        guards(z)
    print("[CERTIFIED] 5 cleared cubic identities on 256 interpolation points, 8 vertices, 2 shift endpoints")
    constants()
    reject(positive,((0,0,0,0),)*4)
    reject(guards,(HALF,0,0,0))
    reject(identities,next(vertices()),((0,0,0,0),)*4)
    print("[CERTIFIED] algebra negative controls",3)


if __name__=="__main__":
    require(__debug__)
    verify()
