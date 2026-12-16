"""[CERTIFIED] Grid clipping, rounded comparison thresholds and the local constants."""
from fractions import Fraction as F
from itertools import product
from coarse import require, reject
import forms as ball

EPS = F(1, 100)
MIN_PRICE = F(24, 49)


def band_guards(z, step, large, directed=False, winners=False):
    # All lengths in units of the board side. Windows shrink by flooring,
    # and the two outer column windows lose an additional unit.
    if not directed:
        ball.guards(z)
    H,A,B,C,m,_,_,_,K,t,u,l,n,_,_ = ball.data(z)
    hl,al,bl,cl = ball.HL,ball.AL+step,ball.BL,ball.CL+step
    hr,ar,br,cr = ball.HR,ball.AR-step,ball.BR,ball.CR-step
    budget = F(1,137) if directed else EPS
    total = 2*budget if directed else EPS
    if directed:
        require(large)
        # Check the ranges used for the integrals and for packing.
        h,a,b,c = z
        v = K-1
        require(abs(h+a-b+c)<=budget and sum(map(abs,z))<=total)
        require(abs(m)<=total and abs(v)<=F(1,240))
        require(abs(h+v)<=budget and abs(a+c-F(2,3)*(b+h))<=total)
        require(0<H-n<A and abs(m)<A and 0<B+l<t+l<H and 0<K-C<K-t<H)
        require(A+H<K and H-B==m and K-2*t==l and K-2*u==n)
        require(0<A+m<A+n and m<n)
        w = F(1,15)
        bl,br = F(11,30),F(19,30)
        hl,hr = F(11,24),F(13,24)
        al,ar = F(1,4)-w,F(1,4)+w
        cl,cr = F(3,4)-w,F(3,4)+w
        require(hl<H<hr and al<A<ar<bl<B<br<t<cl<C<cr and -al>l)
    elif large:
        w = F(23,372)
        al,ar = F(1,4)-w,F(1,4)+w
        cl,cr = F(3,4)-w,F(3,4)+w
        require(w-step>EPS)
    for radius in ball.RADII:
        require(radius - 2*step > total)
    s0,s1,r = F(23,24)-step,F(25,24)+step,F(1,16)+2*step
    g0,g1 = F(5,16)-step,F(17,48)+step
    if large:
        s0,s1,r = F(89,93),F(97,93),F(6,93)
        g0,g1 = F(29,93),F(33,93)
    if winners:
        # Only a step and possibly its two neighbours can differ here.
        # All actual edits are within n/100+1 of a switch.
        require(not directed and step<=F(1,694) and EPS+step<=F(1,48))
        hl,al,bl,cl = (x-F(1,48) for x in ball.CENTRES)
        hr,ar,br,cr = (x+F(1,48) for x in ball.CENTRES)
        s0,s1,r = F(17,18),F(19,18),F(1,12)
        g0,g1 = F(11,36),F(13,36)
        require(2*r+step+EPS/2 < F(9,50))
    if directed:
        s0,s1,r = F(29,30),F(31,30),F(1,20)
        g0,g1 = F(19,60),F(21,60)
        width = F(1,108)
        tilt = F(1,3300)
        require(F(4*total*budget,3*(1-2*total)*MIN_PRICE)<tilt)
        require(MIN_PRICE*(width-budget)>F(2*total**2,1-2*total))
        require(F(budget,1-2*total)<=F(1,98))
        require(1-2*total==F(133,137))
    else:
        width,tilt = F(1,80),F(1,3600)
    outer = F(2*total**2, (1-2*total)*MIN_PRICE)
    # The centre comparison uses the outer zeros. Rounding to a grid
    # threshold changes them by at most half a cell.
    for E, w, left, right in product((-1, 1), repeat=4):
        U = u + E*tilt
        require(H<K-U<1 and H<U+n<1 and U+m<H)
        K1 = K + w*step*F(1, 2)
        L = l + left*(outer + step*F(1, 2))
        R = n + right*(outer + step*F(1, 2))
        require(s0<K1<s1 and -g1<L<-g0 and g0<R<g1 and -r<m<r)
        # Eligibility intervals of the two columns split at t and U.
        require(ar<U<bl and br<t<cl)
        require(0<s0-cr<s1-t<hl and hr<s0-U<s1-al<1)
        require(ar+r<hl and cl-r>hr and hr+r<t and hl-r>U)
        require(r<al and 1-r>cr and 0<bl-r<br+r<1)
        require(g1<hl and hr-g0<A and U+g0>hr and br+g1<1 and 1-g0<=cl)
        require(1-g1>hr and hl+g0>C and t-g0<hl and bl-g1>0 and g0>=ar)
        require(n-H+al>=width and H-cr-l>=width)
        # Packed lengths at the rounded thresholds.
        for x in (hl,hr):
            require(0<x-R<A<x-m<t<x-L<1)
            require(x-R<U<x-m and x-L>C and x+t>K1 and x+U<K1)
        for y in (al,ar):
            require(y+L<0<y+m<H<y+R<1 and H<K1-y<1)
        for y in (bl,br):
            require(0<y+L<H<y+R<1 and 0<y+m<1)
        for y in (cl,cr):
            require(0<y+L<H<y+m<1<y+R and 0<K1-y<H)
        require(hl-ar>m and hr+ar<K1 and hr-cl<m and hl+cl>K1)
        require(al+R>H and hr-R<A and cl-L>H and hl-L>C)
        require(hl-br>L and hr-bl<R)
        # Packed score at the unrounded cuts. The S plateau contains K.
        require(C<K<H+t and H+U<K<1+A)
        require(-t<L<m<R<1-U)

def estimates(norm=750):
    # Common to the total and directed estimates.
    eps,Z = F(2,137),F(133,137)
    middle = F(9,50)
    require(F(12,93)+F(1,3400)+EPS/2 < middle)
    require(F(1,8)+F(5,100)+EPS/2 == middle)
    require(F(1,10)+F(1,70000)+eps/2 < middle)
    cost = F(EPS**2,Z**2*MIN_PRICE)

    # Completing the three squares gives
    # (h+b)^2 - 4(h+b)(a-c)/3 + 4(a-c)^2.
    def paid(i,j):
        v,u = ball.V0,(1,0,1,0)
        return cost*(4*v[i]*v[j]+u[i]*u[j]-F(2,3)*(u[i]*v[j]+u[j]*v[i]))

    for sign,t in product((-1,1),(0,middle)):
        v = [F(sign*eps*x-t*m,Z) for x,m in zip(ball.V0,ball.M0,strict=True)]
        mat = [[F(ball.N[i][j],24)-paid(i,j)-F(v[i]*ball.J0[j]+v[j]*ball.J0[i],2)
                for i in range(4)] for j in range(4)]
        def check_adjustment(sub):
            ball.positive([[mat[i][j]-sub[i][j] for i in range(4)] for j in range(4)])
        check_adjustment([[F(x,35) for x in row] for row in ball.N])
        # The four axis distances, including any edits on both sides
        # of a cut, are recombined with these weights by Cauchy.
        w = (11,10,19,10)
        require(sum(w)==50 and 4*50*14<=min(w)*norm)
        check_adjustment([[F(sum(w),norm*w[i]) if i==j else 0 for j in range(4)]
                          for i in range(4)])
    require(MIN_PRICE**2+(1-MIN_PRICE)**2 < F(5,7)**2)
    require(MIN_PRICE-F(3,49)-F(5,14)==F(1,14))
    require(F(2*eps,norm)<F(1,1024))
    print("[CERTIFIED] displacement loss Q/35 and diagonal comparison", *w,
          "moment loss M/14, squared distance denominator",norm)


def verify():
    ball.verify()
    for large,step in ((False,F(1,100)),(True,F(1,3400))):
        for z in ball.vertices():
            for mesh in (0,step):
                band_guards(z,mesh,large)
    for z,mesh in product(ball.vertices(),(0,F(1,694))):
        band_guards(z,mesh,False,winners=True)
    print("[CERTIFIED] wider pencil bands at equality from 694, 8 vertices, 2 mesh bounds")
    # The directed polytope is the difference of two simplices for
    # (h,a,-b,c), one of additions, one of removals.
    vs = {tuple(F((int(i==j)-int(i==k))*(-1 if i==2 else 1),137) for i in range(4))
          for j,k in product(range(5),repeat=2)}
    require(len(vs)==21)
    for z,mesh in product(vs,(0,F(1,70000))):
        band_guards(z,mesh,True,True)
    print("[CERTIFIED] directed budgets, 20 vertices and origin, two mesh bounds")
    reject(band_guards,next(ball.vertices()),F(1,10),False)
    print("[CERTIFIED] two scales, eight vertices, two mesh bounds, 16 perturbations per vertex")
    estimates()
    reject(estimates,749)
    require(max((7*n*n)%48 for n in range(0,48,2))==28)
    require(28+18<48)
    print("[CERTIFIED] rounding for even sides, two additional negative controls")


if __name__=="__main__":
    require(__debug__)
    verify()
