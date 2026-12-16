"""[CERTIFIED] Conditional prices on the four projections, including grid residues."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from subprocess import run, PIPE
import sys

D = 4096
U = 810*D
axes = ([455,399,903,231,483,195,199,227,391,451,463,487,911,967,975], [63,31,127])
bands = [(0,12),(12,24),(27,32),(32,36),(36,40),(40,45)]
pencils = (list(range(24)), list(range(27,45)))
jit = [6,3,9,3]  # denominator 13

def fields(s):
    inp = iter(s.split())
    prices = {}
    flat = []
    for j,name in enumerate(('p','c','br','bc','g','u','v')):
        rows = 1 if j < 4 else 12
        cols = 48 if j < 5 else len(axes[j-5])
        assert next(inp) == name
        f = [[int(next(inp)) for _ in range(cols)] for _ in range(rows)]
        prices[name] = f
        flat.extend(f)
    assert next(inp,None) is None
    for name in ('p','c'):
        assert max(map(abs,prices[name][0])) <= D
    for name in ('br','bc'):
        assert min(prices[name][0]) >= 0
    for name in ('u','v'):
        assert all(row[0] == 0 for row in prices[name])
    return prices, flat

def signed(prices):
    # Maxima on each half interval, including any slot meeting it in
    # positive length. The two sides of an odd band share a middle slot.
    parts = []
    for l,h in bands:
        parts.extend((range(l,(l+h+1)//2),range(h-1,(l+h)//2-1,-1)))
    for name,full,end in [('p',857,704),('c',936,831)]:
        w = prices[name][0]
        for s in (-1,1):
            f = 384*sum(max([0]+[s*w[i] for i in t])**2 for t in parts)
            e = 384*sum(max(0,s*w[t[0]])**2 for t in parts)
            assert f <= full*D*D and e <= end*D*D
        print('[CERTIFIED] signed squares',name,'unit',D*D,'full',f,'outermost',e)

def triangles():
    corners = [(0,0),(6,0),(6,6),(0,6)]
    out = []
    for i in range(4):
        w = [(3,3),corners[i-1],corners[i]]
        a,b = map(sum,zip(*w))
        assert a%3 == b%3 == 0
        h,l = int(a+b>18),int(a<b)
        assert 2*h+l == (1,0,2,3)[i]
        for j in range(3):
            tri = [(u,v,u+v-6*h,u-v+6*l) for u,v in (w[j-1],w[j],(a//3,b//3))]
            assert all(0 <= x <= 6 for vertex in tri for x in vertex)
            for u,v in zip(tri,tri[1:]+tri[:1]):
                assert ((u[0]-v[0])*jit[1] - (u[1]-v[1])*jit[0]) % 13
            out.append(tri)
    return out

def integral(x):
    assert x == int(x)
    return int(x)

def sections(triangles,axis,p,step):
    # 6*coordinate runs through (p,p+1). Store free-coordinate
    # endpoints times step at p and p+1, using linear interpolation.
    out = []
    for tri in triangles:
        sides = []
        for u,v in zip(tri,tri[1:]+tri[:1]):
            a,b = u[axis],v[axis]
            if min(a,b) <= p and p+1 <= max(a,b):
                c,d = u[int(axis==0)],v[int(axis==0)]
                sides.append([integral(F(step,6)*(c+F((d-c)*(x-a),b-a))) for x in (p,p+1)])
        if not sides:
            out.append(((0,0),(0,0)))
        else:
            assert len(sides) == 2
            lo,hi = sorted(sides)
            assert all(0<=u<=v<=step for u,v in zip(lo,hi))
            out.append((lo,hi))
    return out

def scale(axis,prices):
    # Noncanonical axis masks, or single active bits.
    if axis < 2:
        a = axes[axis]
        return [[(U//D)*row[i] for row in prices[('u','v')[axis]]] for i in range(1,len(a))]
    br,bc = (prices[name][0] for name in ('br','bc'))
    return [[(10*row[j]-br[j]-bc[j])*(U//(10*D)) for row in prices['g']]
            for j in pencils[axis-2]]

def target(axis,k,d,continuous=False):
    # d = twice the residue coordinate times k. Return prices times k.
    if axis < 2:
        masks = axes[axis]
        inc = 3*(axis+1)
        t = []
        for m in masks[1:]:
            edits = [i for i in range(12) if ((m^masks[0])>>i)&1]
            assert 1 <= len(edits) <= (3 if axis==0 else 1)
            assert all(i in (range(2,10) if axis==0 else (5,6)) and i%inc in (0,inc-1)
                       for i in edits)
            t.append(sum(d if i%inc==0 else 2*k-d for i in edits)*(U//(128 if continuous else 162)))
        return t
    t = []
    for j in pencils[axis-2]:
        [(l,h)] = [(l,h) for l,h in bands if l<=j<h]
        t.append(min(2*k*(j-l)+d,2*k*(h-j)-d)*(U//1536))
    return t

def deficits(matrix,counts,goals):
    return [w-sum(z*x for z,x in zip(row,counts)) for row,w in zip(matrix,goals)]

def vertices(axis,step,p,sec,matrix):
    mass = []
    slopes = []
    for u in (0,1):
        w = [hi[u]-lo[u] for lo,hi in sec]
        assert sum(w) == step
        mass.append(w)
        d = 2*(p+u)*(step//6)
        for cont in (True,False):
            q = deficits(matrix,w,target(axis,step,d,cont))
            assert max(q) <= 0
        slopes.append([-e for e in q])
    return mass,slopes

def seeds(axis,step,p,sec):
    free = jit[int(axis==0)]
    for k in range(1,2*step+1):
        for i in range(k):
            z = 6*(13*i+jit[axis])-13*p*k
            w = 13*k-z
            if not (0 < w < 13*step and 0 < z < 13*step):
                continue
            assert (2*i+1<=k if p<3 else 2*i+1>=k)
            def side(uv):
                a,b = uv
                v,r = divmod(w*a+z*b-free*step,13*step)
                assert r != 0
                return v
            counts = [side(hi)-side(lo) for lo,hi in sec]
            assert sum(counts)==k and min(counts)>=0
            yield k,i,counts

def cost(axis,short,intercepts,slopes):
    # For translated counts at fixed k, split alternatives by
    # the larger slope. Summing over this translation coordinate
    # gives an upper bound simultaneously for all fixed k.
    terms = [(a,b,c) for a,b,c in zip(intercepts,*slopes) if a>0]
    total = 0
    for part in (0,1):
        xs = [(a,max(b,c),min(b,c)) for a,b,c in terms if int(b>c)==part]
        assert all(b>0 and c>=0 for a,b,c in xs)
        for v in range(max(((a+b-1)//b for a,b,c in xs),default=0)):
            f = [max(0,a-b*v-c*max(0,short-v)) for a,b,c in xs]
            total += max(f) if axis<2 else sum(f)
    return total

def direct(k,tri):
    # Cross-check the section count by literal point membership.
    data = [[[0]*12 for _ in range(k)] for _ in range(4)]
    for i,j in product(range(k),repeat=2):
        phase = 2*(i+j>=k)+(i<j)
        start = (3,0,6,9)[phase]
        found = []
        for t in range(start,start+3):
            tr = tri[t]
            s = [(u[0]-v[0])*(6*(13*j+3)-13*k*u[1])-(u[1]-v[1])*(6*(13*i+6)-13*k*u[0])
                 for u,v in zip(tr,tr[1:]+tr[:1])]
            if max(s)<0 or min(s)>0:
                found.append(t)
        [t] = found
        for axis,index in enumerate((i,j,(i+j)%k,(i-j)%k)):
            data[axis][index][t] += 1
    return data

def project(prices):
    assert U%162 == U%128 == U%1536 == U%(10*D) == 0
    tri = triangles()
    checks = {k:direct(k,tri) for k in [1,2,3,5,6,7,10,13,17,18,19,23,35,36,51,72,73,113,143]}
    c = [[0]*72 for _ in range(2)]
    rows,base = [],[]
    for axis in range(4):
        step = 72
        matrix = scale(axis,prices)
        n = hits = 0
        for p in range(6):
            sec = sections(tri,axis,p,step)
            w,slopes = vertices(axis,step,p,sec,matrix)
            if axis<2:
                sections(tri,axis,p,18)  # also integral under the shorter translations
                rows.extend([[integral(F(t,4)) for t in a] for a in w])
            for k,i,m in seeds(axis,step,p,sec):
                n += 1
                if k in checks:
                    assert m == checks[k][axis][i]
                    hits += 1
                if axis < 2:
                    z = 6*(13*i+jit[axis])-13*p*k
                    if max(z,13*k-z) < 13*18:
                        base.append(m)
                e = deficits(matrix,m,target(axis,k,2*i+1))
                for h,cut in enumerate((1,416)):
                    v = cost(axis,max(0,-((k-cut)//step)),e,slopes)
                    for r in range(k%step,72,step):
                        c[h][r] += v
        assert n == step*step
        print('[CERTIFIED] projection',axis,'step',step,'seeds',n,'literal samples',hits)
    print('[CERTIFIED] budget unit',U,'peak all',max(c[0]),'from 416',max(c[1]))
    assert max(c[0]) <= 113*U and max(c[1]) <= 64*U
    assert len(base)==648 and len(rows)==24
    for j in range(2):
        rows.append([324])
        rows.extend(base[324*j:324*(j+1)])
    return rows

def encode(rows):
    return ''.join(' '.join(map(str,row))+'\n' for row in rows)

def main(exe,mode):
    f = Path(__file__).with_name('fields.txt').read_text()
    prices,flat = fields(f)
    signed(prices)
    rows = project(prices)
    good = encode(flat+rows)
    # Reach the semantic checks with plausible alterations at several stages.
    def corrupt(i,j,d=1):
        bad = [r[:] for r in flat+rows]
        bad[i][j] += d
        return encode(bad)
    for text,reason in [(good+'1\n','trailing input'),(corrupt(0,0),'slot symmetry'),
                        (corrupt(4,2),'tile symmetry'),(corrupt(len(flat),0),'section mass'),
                        (corrupt(28,0),'ordinary symmetry')]:
        p = run([exe,'fast'],input=text,stdout=PIPE,stderr=PIPE,text=True,check=False)
        assert p.returncode==1 and p.stderr.strip()=='reject: '+reason
    print('[CERTIFIED] five altered tables rejected',flush=True)
    run([exe,mode],input=good,text=True,check=True)

if __name__=='__main__':
    assert __debug__ and sys.flags.optimize == 0
    main(*sys.argv[1:])
