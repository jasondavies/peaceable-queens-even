"""Independent literal prices and board counts for the sample replay."""
BASE = 8169600
ALL = (1<<12)-1
PENCIL = (1<<24)-1


def require(condition):
    if not condition:
        raise ValueError("failed residue check")


def reverse(t, n):
    return int(format(t, "0"+str(n)+"b")[::-1], 2)


def spin(t, j):
    return 2*((t >> j) & 1)-1


def profiles(raw):
    rows = [tuple(map(int, line.split())) for line in raw.splitlines()]
    require(rows[0] == (BASE, 38) and len(rows) == 39)
    base = (0,0,0,0,0,4,5,6,8,9,10,12)
    w = tuple((BASE*9//80)*x for x in base+base[::-1])
    bank = [((-1,)*6, (w,)*3+((0,)*24,)*6)]
    for i, (j,*data) in enumerate(rows[1:], 1):
        marks = tuple(data[:6])
        require(i == j and len(marks) == 6 and all(-1 <= u < 24 for u in marks))
        coeff = data[6:]
        require(all(abs(x) <= 4*BASE for x in coeff))
        require(len(coeff) == 24*(3+sum(1 for x in marks if x >= 0)))
        vv = []
        for present in (True,)*3+tuple(m>=0 for m in marks):
            vv.append(tuple(coeff[:24]) if present else (0,)*24)
            if present:
                coeff = coeff[24:]
        require(not coeff)
        bank.append((marks,tuple(vv)))
    return bank


def assignments(raw, bank):
    rows = [tuple(map(int,line.split())) for line in raw.splitlines()]
    require(rows[0] == (328,) and len(rows) == 329)
    table = {}
    for a,b,p in rows[1:]:
        require(0 <= a <= ALL and a.bit_count() == 5 and 0 <= b <= ALL and b.bit_count() == 7)
        require((a,b) not in table and 0 < p < len(bank))
        table[a,b] = p
    require(set(table.values()) == set(range(1,39)))
    return table


def price(prof, t, slot):
    marks,v = prof
    a,b = marks[slot],marks[slot+3]
    index = slot+3*int(a>=0 and spin(t,a)>0)
    factor = 0 if b<0 else spin(t,b)
    return sum(spin(t,j)*(x+factor*y) for j,(x,y) in enumerate(zip(v[index],v[slot+6],strict=True)))


def physical(r,c,s,d,p):
    white = black = 0
    for i in range(12):
        for j in range(12):
            b = (r>>i)&1
            if b == (c>>j)&1 == (s>>(i+j+p//2))&1 == (d>>(12+i-j-p%2))&1:
                white += b
                black += 1-b
    return white,black


DEN = 490176000


def row_data(raw):
    rows = [list(map(int,s.split())) for s in raw.splitlines()]
    unit, size, pairs = rows[0]
    require(unit==DEN and 1<=size<=pairs==9776)
    require(len(rows)==1+size+pairs)
    bank = []
    for w in rows[1:1+size]:
        m = tuple(w[:6])
        require(len(m)==6 and all(-1<=i<24 for i in m))
        pos = 6
        q = []
        for i in (*[0]*3,*m):
            if i < 0:
                q.append((0,)*24)
            else:
                v = tuple(w[pos:pos+24])
                require(len(v)==24 and all(abs(x)<=4*unit for x in v))
                q.append(v)
                pos += 24
        require(pos==len(w))
        bank.append((m,tuple(q)))
    require(len(set(bank)) == size)
    table = {}
    for a,b,p in rows[1+size:]:
        require(0<=a<=ALL and 0<=b<=ALL and 0<=p<size)
        require(a.bit_count()<6<b.bit_count() and b.bit_count()-a.bit_count()>2)
        require((a,b) not in table)
        table[a,b] = p
    require(set(table.values())==set(range(size)))
    return bank,table


def choices(raw):
    lines = raw.splitlines()
    require(lines[0]=="44998" and len(lines)==44999)
    table = {}
    for line in lines[1:]:
        a,b,k = map(int,line.split())
        require(0<=a<=ALL and 0<=b<=ALL and k in (0,10))
        require(a.bit_count()<6<b.bit_count() and b.bit_count()-a.bit_count()>2)
        require((a,b) not in table)
        table[a,b] = k
    require(sum(x==0 for x in table.values())==9776)
    return table


def cell(a,b,p,r,c,x,y,u,v,g,s,d):
    w,k = physical(a,b,s,d,p)
    row = (6-a.bit_count())*(price(r,s,x)+price(r,d,y))
    mask = PENCIL if g else 0
    sign = b.bit_count()-6 if g else 6-b.bit_count()
    col = sign*(price(c,s^mask,u)+price(c,reverse(d,24)^mask,v))
    return 4*DEN*(w+k-42)+row+col
