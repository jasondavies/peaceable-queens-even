#if defined(__AVX512F__) && !defined(SCALAR)
#include <immintrin.h>
#endif
// The orientation test. Both axes have arbitrary mask populations.
// Each pass uses integral prices. Cell masks are in physical order.
#include <unordered_map>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace {
using i64 = std::int64_t;
using Bits = std::uint64_t;
using Mask = std::uint32_t;
using Pair = std::pair<Mask,Mask>;
constexpr int n = 12, half = 24, size = 48;
constexpr Mask count = Mask(1)<<n, all = count-1;
constexpr Bits bit(int i) { return Bits(1)<<i; }
int low(Bits s) { assert(s); return __builtin_ctzll(s); }
int pop(Mask a) { return __builtin_popcount(a); }
using Loads = std::array<i64,size>;
using Line = std::array<i64,half>;
void check(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}
Mask rev(Mask r) {
    Mask b = 0;
    for (int i = 0; i < n; ++i) b = 2*b+((r>>i)&1);
    return b;
}
Mask canon(Mask r) { return std::min(r,rev(r)); }

// Each table is used on S and D in a row pair's coordinate system.
// Slot i uses block i or i+3 chosen by the first mark. Add block i+6
// times the spin at the second mark if that mark is present.
struct Profile {
    int mark[3] = {-1,-1,-1};
    int extra[3] = {-1,-1,-1};
    Line q[9]{};
    bool simple = false;
};

struct Task {
    Mask a, b;
    int id;
    Mask word(int i) const { return i ? b : a; }
};

struct Data {
    i64 den;
    std::vector<Profile> bank;
    std::vector<Task> tasks;
    Data() {
        std::set<Pair> listed;
        std::ifstream f("profiles.txt"), g("pairs.txt");
        int nprof, nt;
        f >> den >> nprof;
        check(f && 80 <= den && den <= 1000000000 && den%80 == 0 &&
              1 <= nprof && nprof <= 127,"profile header");
        bank.resize(nprof+1);
        constexpr int w[] = {0,0,0,0,0,4,5,6,8,9,10,12};
        Profile& p0 = bank[0];
        for (int i = 0; i < 3; ++i) for (int j = 0; j < half; ++j)
            p0.q[i][j] = den/80 * 9 * w[std::min(j,23-j)];
        p0.simple = true;
        for (int z = 1; z <= nprof; ++z) {
            Profile& p = bank[z];
            int id;
            f >> id;
            check(f && id == z,"profile id");
            for (int& i : p.mark) f >> i;
            for (int& i : p.extra) f >> i;
            p.simple = true;
            for (int j = 0; j < 3; ++j) {
                check(f && -1 <= p.mark[j] && p.mark[j] < half &&
                      -1 <= p.extra[j] && p.extra[j] < half,"mark");
                if (p.mark[j] >= 0 || p.extra[j] >= 0) p.simple = false;
            }
            for (int i = 0; i < 9; ++i) {
                if ((3 <= i && i < 6 && p.mark[i-3] < 0) ||
                    (6 <= i && p.extra[i-6] < 0)) continue;
                for (i64& a : p.q[i]) {
                    f >> a;
                    check(f && -4*den <= a && a <= 4*den,"coefficient");
                }
            }
            if (p.q[1] != p.q[0] || p.q[2] != p.q[0]) p.simple = false;
        }
        g >> nt;
        check(g && 1 <= nt && nt <= 2000,"number of pairs");
        std::set<int> used;
        for (int i = 0; i < nt; ++i) {
            Task t{};
            g >> t.a >> t.b >> t.id;
            check(g && t.a < count && pop(t.a)==5 && t.b < count &&
                  pop(t.b)==7 && 0 < t.id && t.id <= nprof,"pair");
            check(listed.emplace(t.a,t.b).second,"duplicate");
            tasks.push_back(t);
            used.insert(t.id);
        }
        std::string spare;
        check(!(g >> spare) && g.eof() && !(f >> spare) && f.eof(),"trailing data");
        check(int(used.size()) == nprof,"unused profile");
    }
};

struct Cell {
    Mask a,b;
    int phase, row, sum, diff, col, csum, cdiff, flip;
};

// An antisymmetric transfer f on a link of capacity c may take any value
// in [-c,c]. Sending d from u to v subtracts d from the load at u and
// adds it at v. The remaining capacities are c-f and c+f.
struct Transport {
    // [CERTIFIED] Project a superset of all cuts within budget of the
    // maximum, retaining the two pencils from a common marked branch.
    // A load or link within budget may be violated.
    static constexpr Bits selected=(Bits(1)<<19)-(Bits(1)<<5);
    static constexpr Bits both=selected|(selected<<24);
    bool collecting=false;
    i64 threshold=0;
    std::set<Bits> cuts;
    void extend(Bits in,Bits out,const Bits *reach,const Bits *pre){
        if(in&out)return;
        Bits rest=both&~(in|out);
        if(!rest){
            cuts.insert(((in&selected)>>5)|(((in>>24)&selected)<<9));
            return;
        }
        int i=low(rest);
        extend(in|reach[i],out,reach,pre);
        extend(in,out|pre[i],reach,pre);
    }
    void collect(i64 budget){
        Bits reach[size]{},pre[size]{},in=0,out=0;
        for(int i=0;i<size;++i){
            reach[i]=bit(i);
            for(int j=0;j<size;++j)
                if((adj[i]&bit(j))&&residual[i][j]>budget)reach[i]|=bit(j);
        }
        for(int k=0;k<size;++k)for(int i=0;i<size;++i)
            if(reach[i]&bit(k))reach[i]|=reach[k];
        for(int i=0;i<size;++i)for(int j=0;j<size;++j)
            if(reach[i]&bit(j))pre[j]|=bit(i);
        for(int i=0;i<size;++i){
            if(h[i]>budget)in|=reach[i];
            if(h[i]< -budget)out|=pre[i];
        }
        check(!(in&out),"residual closure");
        extend(in,out,reach,pre);
    }

    i64 residual[size][size];
    Bits adj[size], layer[size+1], seen = 0;
    Loads h;
    void link(int u, int v, i64 cap) {
        assert(0 <= u && u < half && half <= v && v < size && cap > 0);
        assert(!(adj[u] & bit(v)));
        residual[u][v] = residual[v][u] = cap;
        adj[u] |= bit(v);
        adj[v] |= bit(u);
    }
    i64 route(int u, int depth, i64 amount) {
        if (!depth) {
            assert(h[u] < 0);
            i64 z = std::min(-h[u], amount);
            h[u] += z;
            if (!h[u]) layer[0] &= ~bit(u);
            return z;
        }
        i64 rest = amount;
        Bits choices = adj[u] & layer[depth-1];
        while (choices) {
            int v = low(choices);
            choices &= choices-1;
            i64 take = std::min(rest, residual[u][v]);
            i64 z = route(v, depth-1, take);
            assert(0 <= z && z <= take);
            if (!z) continue;
            residual[u][v] -= z;
            residual[v][u] += z;
            if (!residual[u][v]) adj[u] &= ~bit(v);
            adj[v] |= bit(u);
            rest -= z;
            if (!rest) return amount;
        }
        layer[depth] &= ~bit(u);
        return amount-rest;
    }

    // All paths end at a negative load. The sum of absolute loads drops by
    // twice the amount sent. No optimality of this path algorithm is assumed.
    i64 send(i64 need) {
        Bits src = 0, dest = 0, front[size+1];
        for (int i = 0; i < size; ++i) {
            src |= Bits(h[i] > 0) << i;
            dest |= Bits(h[i] < 0) << i;
        }
        while (need > 0) {
            seen = src;
            int depth = 0;
            Bits w = src;
            front[0] = w;
            while (w && !(w & dest)) {
                Bits a = 0;
                while (w) {
                    a |= adj[low(w)];
                    w &= w-1;
                }
                w = a & ~seen;
                seen |= w;
                front[++depth] = w;
            }
            if (!w) break;
            Bits old = dest & w;
            layer[0] = old;
            for (int i = 1; i < depth; ++i) layer[i] = front[depth-i];
            layer[depth] = src;
            Bits todo = src;
            i64 before = need;
            while (todo && layer[0]) {
                int u = low(todo);
                todo &= todo-1;
                i64 z = route(u, depth, h[u]);
                h[u] -= z;
                if (!h[u]) src &= ~bit(u);
                need -= z;
                if (need <= 0) return need;
            }
            assert(need < before);
            dest ^= old ^ layer[0];
        }
        return need;
    }

    i64 branches = 0, scans = 0, attain = 0;
    static int spin(Bits y, int j) { return 2*int((y>>j)&1)-1; }

    i64 maximum(const Cell& e, const Data& data) {
        const i64 den = data.den, cap = 2*den, pin = 1024*den;
        const int plus = e.phase/2, minus = e.phase%2;
        const int fr = 6-pop(e.a), fc = 6-pop(e.b);
        check(-6 <= fr && fr <= 6 && -6 <= fc && fc <= 6,"population");
        const int pos[] = {0,24,0,47}, dir[] = {1,1,1,-1};
        const int slot[] = {e.sum,e.diff,e.csum,e.cdiff};
        const int sign[] = {fr,fr,fc,fc};
        const Profile* row = &data.bank[e.row];
        const Profile* col = &data.bank[e.col];
        const Profile* pr[] = {row,row,col,col};
        // A single physical bit may be used by several price functions.
        int marked[8], len = 0;
        for (int i = 0; i < 4; ++i) if (sign[i]) {
            const auto& p = *pr[i];
            for (int x : {p.mark[slot[i]],p.extra[slot[i]]}) if (x >= 0) {
                int j = pos[i]+dir[i]*x;
                if (std::find(marked,marked+len,j) == marked+len) marked[len++] = j;
            }
        }

        Loads cell{}, moved{};
        std::fill_n(adj,size,Bits(0));
        for (int i = 0; i < n; ++i) {
            bool white = (e.a>>i)&1;
            i64 z = white ? cap : -cap;
            Mask cols = white ? e.b : all^e.b;
            while (cols) {
                int j = low(cols);
                cols &= cols-1;
                int u = i+j+plus, v = 36+i-j-minus;
                link(u,v,cap);
                cell[u] += z;
                cell[v] += z;
            }
        }
        const i64 base = (4*fr*fc-24)*den;
        i64 best = -10000*den;
        Bits winner = 0;
        for (int pattern = 0; pattern < (1<<len); ++pattern) {
            ++branches;
            Loads raw = cell;
            Bits assign = 0;
            for (int j = 0; j < len; ++j) {
                bool high = (pattern>>j)&1;
                if (high) assign |= bit(marked[j]);
                raw[marked[j]] += high ? pin : -pin;
            }
            for (int i = 0; i < 4; ++i) if (sign[i]) {
                int k = slot[i];
                const Profile& p = *pr[i];
                int f = (i>=2 && e.flip) ? -1 : 1;
                int x = p.mark[k], y = p.extra[k];
                bool alt = x >= 0 && f*spin(assign,pos[i]+dir[i]*x)>0;
                int b = y < 0 ? 0 : f*spin(assign,pos[i]+dir[i]*y);
                for (int j = 0; j < half; ++j) {
                    i64 q = p.q[k+3*int(alt)][j]+b*p.q[k+6][j];
                    raw[pos[i]+dir[i]*j] += 2*sign[i]*q;
                }
            }

            i64 norm = 0;
            for (int j = 0; j < size; ++j) {
                h[j] = raw[j]+moved[j];
                norm += std::abs(h[j]);
            }
            i64 current = base-len*(pin/2)+norm/2;
            // A project query retains ties with its fixed threshold.
            // Ordinary maxima need only strict improvements on best.
            i64 floor=collecting?threshold:best;
            i64 tie=collecting?1:0;
            if (current+tie <= floor) continue;
            ++scans;
            i64 left = send(current-floor+tie)-tie;
            i64 after = 0;
            for (int j = 0; j < size; ++j) {
                moved[j] = h[j]-raw[j];
                after += std::abs(h[j]);
            }
            assert(base-len*(pin/2)+after/2 == floor+left);
            if (left+tie <= 0) continue;
            if (collecting) collect(left);
            if (floor+left <= best) continue;
            for (int j = 0; j < len; ++j)
                check(((seen^assign)&bit(marked[j])) == 0,"pin");
            best=floor+left;
            winner = seen;
        }
        // The transport supplied all upper bounds. Check that the
        // maximum is attained using the literal cell and price formulas.
        // For column j, the sum index is i+j+plus and the reversed
        // difference index is 11-i+j+minus. Read a whole row at once.
        int agreements = 0;
        Mask back=(rev(Mask(winner>>24))<<n) | rev(Mask(winner>>36));
        for (int i=0;i<n;++i) {
            Mask s=Mask(winner>>(i+plus)), d=back>>(11-i+minus);
            agreements+=pop((e.a>>i)&1 ? e.b & s & d : all & ~(e.b | s | d));
        }
        i64 value = 4*den*(agreements-42);
        for (int i = 0; i < 4; ++i) if (sign[i]) {
            const Profile& p = *pr[i];
            int k = slot[i];
            auto sp = [&](int j) {
                int t = i%2 ? (i==3 ? 47-j : half+j) : j;
                return (i >= 2 && e.flip) ? -spin(winner,t) : spin(winner,t);
            };
            int a = p.mark[k] < 0 ? 0 : int(sp(p.mark[k]) == 1);
            int b = p.extra[k] < 0 ? 0 : sp(p.extra[k]);
            i64 cost = 0;
            for (int j = 0; j < half; ++j)
                cost += sp(j)*(p.q[k+3*a][j]+b*p.q[k+6][j]);
            value += ((i>=2 && e.flip) ? -sign[i] : sign[i])*cost;
        }
        check(value == best, "nonattaining physical cut");
        ++attain;
        return best;
    }
};

// Phases for the two rows, followed by the sum and difference price
// slots in the first row and then the second. The Lean file derives
// these thirteen choices for all ordered row offsets.
constexpr int cases[][6] = {
    {0,0,0,0,0,0}, {0,0,1,0,0,1}, {1,0,0,2,0,0}, {1,0,1,2,0,1},
    {1,1,0,2,0,2}, {1,2,0,1,1,0}, {1,2,0,2,2,0}, {1,2,1,1,1,1},
    {1,2,1,2,2,1}, {1,3,0,1,1,2}, {1,3,0,2,2,2},
    {3,3,2,1,1,2}, {3,3,2,2,2,2}
};

// u and v below give the row template at column j and the column template at row i.
// A slot on a difference pencil is the complement of the last comparison
// number in cases. The column-oriented difference pencil is reversed.
struct Corner {
    int i,j,flip,phase,x,y,s,t;
    auto key() const { return std::make_tuple(i,j,flip,phase,x,y,s,t); }
};

struct Templates {
    std::vector<Corner> cell;
    std::vector<std::array<int,4>> rectangles;
    Templates() {
        for (int g = 0; g < 2; ++g)
        for (const auto& x : cases) for (const auto& y : cases)
        for (const auto& r : cases) for (const auto& s : cases) {
            Corner a[4]{};
            bool match = true;
            for (int i = 0; i < 2; ++i) for (int j = 0; j < 2; ++j) {
                const auto& u = j ? y : x;
                const auto& v = i ? s : r;
                int h = j^g;
                if (u[i] != (v[h]^1)) match = false;
                a[2*i+j] = {i,j,g,u[i],u[2+2*i],2-u[3+2*i],v[2+2*h],2-v[3+2*h]};
            }
            if (!match) continue;
            std::array<int,4> ids{};
            for (int j = 0; j < 4; ++j) {
                auto it = std::find_if(cell.begin(),cell.end(),
                    [&](const Corner& c) { return c.key()==a[j].key(); });
                ids[j] = int(it-cell.begin());
                if (it == cell.end()) cell.push_back(a[j]);
            }
            rectangles.push_back(ids);
        }
        check(cell.size()==144 && rectangles.size()==592,"template count");
    }
};

struct Check {
    Data data;
    Templates patterns;
    Transport flow;
    std::unordered_map<Bits,i64> cache;
    static constexpr i64 denominator=490176000, inf=1000000*denominator;

    i64 value(Cell e) {
        // A constant slot vector with no marks also ignores the flip.
        if (data.bank[e.row].simple) e.sum = e.diff = 0;
        if (data.bank[e.col].simple) e.csum = e.cdiff = e.flip = 0;
        Bits key = (Bits(e.a)<<12)+e.b;
        key = (key<<2)+e.phase;
        key = (key<<18)+(9*e.row+3*e.sum+e.diff);
        key = (key<<18)+(9*e.col+3*e.csum+e.cdiff);
        key = (key<<1)+e.flip;
        auto it = cache.find(key);
        if (it != cache.end()) return it->second;
        i64 z = flow.maximum(e,data);
        cache.emplace(key,z);
        return z;
    }

};
// [CERTIFIED] Search the closed score interval of width 1/160.
// Every comparison is shifted up by 1/160 for screening.
// Undo this shift with the actual population weights to check the sign.
struct Baseline: Check {
    static constexpr int custom=9776, changes=35222;
    std::vector<unsigned char> choice;
    int kind(Mask a,Mask b) const {return choice[a*count+b];}
    // Return the row-frame templates at the two columns and the column
    // templates at the two rows, respectively, on any qualifying rectangle.
    void publish(const Task& t,const Task& c,const i64 *w) const{
        int a=0,b=0;
        for(const auto& r:patterns.rectangles){
            if(w[r[0]]+w[r[1]]+w[r[2]]+w[r[3]]<0)continue;
            auto bit=[&](int lo,int hi,bool col){
                const Corner& x=patterns.cell[r[lo]];
                const Corner& y=patterns.cell[r[hi]];
                std::array<int,6> key{};
                if(!col)key={x.phase,y.phase,x.x,2-x.y,y.x,2-y.y};
                else key={x.phase^1,y.phase^1,x.s,2-x.t,y.s,2-y.t};
                for(int k=0;k<13;++k)if(std::equal(key.begin(),key.end(),cases[k]))return 1<<k;
                check(false,"phase pattern");
                return 0;
            };
            a|=bit(0,2,false)|bit(1,3,false);
            int g=patterns.cell[r[0]].flip;
            b|=bit(g,g^1,true)|bit(g+2,(g^1)+2,true);
        }
        check(a && b,"empty pair scan");
        std::cout<<"E "<<t.a<<" "<<t.b<<" "<<c.a<<" "<<c.b<<" "<<a<<" "<<b<<"\n";
    }
    void singleOut(const Task& t,Mask y,int bits){
        check(bits,"empty singleton");
        std::cout<<"S "<<t.a<<" "<<t.b<<" "<<y<<" "<<bits<<"\n";
    }
    explicit Baseline(const std::string& file):choice(count*count,9) {
        setup();
        for(const auto &t:data.tasks)choice[t.a*count+t.b]=1;
        std::ifstream f(file);
        int m;f>>m;
        check(f&&m==custom+changes,"count");
        for(int h=0;h<m;++h){
            Mask x,y;int k;f>>x>>y>>k;
            check(f&&x<count&&y<count&&pop(x)<6&&pop(y)>6
                  &&(pop(x)<5||pop(y)>7)&&(k==10||k==0)&&kind(x,y)==9,"assignment");
            choice[x*count+y]=k;
        }
        std::string junk;
        check(!(f>>junk)&&f.eof(),"extra data");
        check(std::count(choice.begin(),choice.end(),0)==custom,"custom count");
    }

    static Mask dual(Mask a) { return canon(all^a); }
    static constexpr int FL=0,FH=12;
    std::vector<Mask> opp, lo;
    std::array<std::vector<Mask>,13> by;
    std::array<int,count> position{};
    int id[11]{};
    void setup() {
        for (int k=FL;k<=FH;++k)
            for (Mask a=0;a<count;++a) if (pop(a)==k && canon(a)==a) {
                by[k].push_back(a);
                if (k<6) lo.push_back(a);
                position[a]=int(opp.size());
                opp.push_back(a);
            }
        check(opp.size()==2080 && lo.size()==804 && by[6].size()==472,"words");
        check(data.tasks.size()==328 && data.den%80==0,"inherited prices");
        id[9]=0;
        Profile p=data.bank[0];
        for (auto& q : p.q) for (i64& v : q) {
            check(v%9==0,"default");
            v=v/9*10;
        }
        id[10]=int(data.bank.size());
        data.bank.push_back(p);
    }
    using Hit=std::array<int,4>;
    using Matrix=std::vector<std::vector<Hit>>;
    Matrix nine, tenNine, ten;
    void make(Matrix& M,int k,int m) {
        M.resize(count);
        for (Mask r=0;r<count;++r)
            if (FL<=pop(r) && pop(r)<=FH && pop(r)!=6) M[r].resize(opp.size());
        constexpr int row[4]={0,2,1,3}, col[4]={3,1,2,0};
        check(60*data.den==denominator,"scale");
        // Compress to units of the inherited denominator divided by 160 and add exactly four such units.
        const i64 step=data.den/80;
        for (auto r : lo) {
            for (Mask c : opp) {
                for (int h=0;h<4;++h) {
                    i64 z=flow.maximum({r,c,h,id[k],0,0,id[m],0,0,0},data);
                    check(z%step==0 && std::abs(z/step)<1000000,"compressed integer");
                    int val=2*int(z/step)+4;
                    M[r][position[c]][h]=val;
                    M[rev(r)][position[c]][row[h]]=val;
                    int j=position[dual(c)], f=dual(c)==(c^all)?h:col[h];
                    M[r^all][j][f]=val;
                    M[rev(r^all)][j][row[f]]=val;
                }
            }
        }
        std::cout<<"matrix "<<k<<" by "<<m<<" evaluations "<<flow.attain<<std::endl;
    }
    static int independent(const Hit& a) {
        return std::max(std::max(a[0],a[1]),std::max(a[2],a[3]));
    }
    static int together(const Hit& a,const Hit& b,int u,int v) {
        // The six different phase pairs amongst the thirteen cases.
        int l=v*std::max(a[0],a[1])+u*b[0];
        int r=v*std::max(a[1],a[3])+u*b[3];
        int m=v*a[1]+u*std::max(b[1],b[2]);
        return std::max(std::max(l,r),m);
    }
    int testDefault(Mask r,Mask s,const Matrix& table) const {
        const auto& a=table[r];
        const auto& b=table[s];
        int u=6-pop(r), v=pop(s)-6;
        int q[13]{};
        int t=0;
        for (int k=FL;k<=FH;++k) {
            int best=-10000000;
            for (int j=0;j<int(by[k].size());++j,++t) {
                int z=v*independent(a[t])+u*independent(b[t]);
                best=std::max(best,z);
            }
            q[k]=best;
        }
        int top=q[6];
        for (int g=1;g<=6-FL;++g) for (int h=1;h<=FH-6;++h) {
            top=std::max(top,h*q[6-g]+g*q[6+h]);
        }
        return top;
    }
    i64 pairs=0,specialCount=0,unrestricted=0,direct=0,cross=0,filtered=0;
    int hit(const Matrix& M,Mask a,Mask b,int phase) const {
        constexpr int column[4]={3,1,2,0};
        return M[a][position[canon(b)]][b==canon(b)?phase:column[phase]];
    }
    int rectangle(const Matrix& M,Mask a,Mask b,Mask c,Mask d) const {
        int u=6-pop(a),v=pop(b)-6,g=6-pop(c),h=pop(d)-6;
        i64 scores[144];int n0=0;
        for(auto &w:patterns.cell){
            Mask y=(w.j^w.flip)?d:c;
            int x=hit(M,w.i?b:a,w.flip?y^all:y,w.phase);
            scores[n0++]=x*(w.i?u:v)*((w.j^w.flip)?g:h);
        }
        i64 best=-1000000000;
        for(auto &t:patterns.rectangles)
            best=std::max(best,scores[t[0]]+scores[t[1]]+scores[t[2]]+scores[t[3]]);
        if(best>=0)publish({a,b,0},{c,d,0},scores);
        return int(best);
    }
    void opponents(Mask a,Mask b,int m,const Matrix& M) {
        int u=6-pop(a),v=pop(b)-6;
        int q[count]{};
        std::vector<std::pair<int,Mask>> high;
        int left=-100000000,right=left;
        for (Mask y:opp) {
            int z=together(M[a][position[y]],M[b][position[y]],u,v);
            int r=pop(y)-6;
            if (!r) {
                if (m==9) {
                    check(z<=4*(u+v),"singleton");
                    if(z>=0){
                        int bits=0;
                        for(int w=0;w<13;++w){
                            int x=v*hit(M,a,y,cases[w][0])+u*hit(M,b,y,cases[w][1]);
                            if(x>=0)bits|=1<<w;
                        }
                        singleOut({a,b,0},y,bits);
                    }
                }
            } else {
                int w=z*(60/std::abs(r));
                q[y]=w;
                if (r<0) left=std::max(left,w);
                else right=std::max(right,w);
            }
        }
        if(left+right<0){++direct;return;}
        ++cross;
        for (Mask d:lo) if(left+q[dual(d)]>=0) high.emplace_back(q[dual(d)],dual(d));
        std::sort(high.rbegin(),high.rend());
        for(Mask c:lo)if(q[c]+right>=0)for(auto [z,d]:high){
            if(q[c]+z<0)break;
            ++filtered;
            for(bool flip:{false,true}){
                Mask r=flip?all^d:c,s=flip?all^c:d;
                for(Mask x:{r,rev(r)})for(Mask y:{s,rev(s)}){
                    if(kind(x,y)!=m)continue;
                    ++pairs;
                    int w=rectangle(M,a,b,x,y);
                    check(w<=4*(u+v)*(pop(y)-pop(x)),"incompatible defaults");
                }
            }
        }
    }
    void verify() {
        make(nine,9,9);make(tenNine,10,9);make(ten,10,10);
        check(lo.size()==804 && opp.size()==2080,"model");
        int classes=0,n9=0,n10=0,n0=0;
        for(int i=0;i<int(lo.size());++i)
        for(int j=i;j<int(lo.size());++j){

            ++classes;
            Mask a=lo[i],b=dual(lo[j]);
            bool initial=testDefault(a,b,nine)<0;
            unrestricted+=initial;
            std::set<Pair> todo;
            for(bool swap:{false,true}){
                Mask r=swap?all^b:a,s=swap?all^a:b;
                for(Mask x:{r,rev(r)})for(Mask y:{s,rev(s)}){
                    if(!todo.emplace(x,y).second)continue;
                    int k=kind(x,y);
                    if(k==0||k==1){++n0;continue;}
                    if(k==9){
                        ++n9;
                        if(!initial)opponents(x,y,9,nine);
                    }else{
                        check(k==10,"assignment ten");
                        ++n10;
                        opponents(x,y,9,tenNine);
                        opponents(x,y,10,ten);
                    }
                }
            }
        }
        check(classes==323610 && n9+n10+n0==1586*1586 && n0==custom+328 && n10==changes,"coverage");
        std::cout<<"classes "<<classes<<" independent "<<unrestricted
                 <<" directed "<<n9<<" "<<n10<<" custom "<<n0<<std::endl;
        std::cout<<"direct "<<direct<<" filtered "<<cross<<" pairs "<<filtered
                 <<" rectangles "<<pairs<<" flows "<<flow.scans<<std::endl;
        std::cout<<"[CERTIFIED] both default profiles"<<std::endl;
    }
};
struct Extended:Baseline {
    std::vector<Task> allrows;
    Extended(const std::string& baseFile,const std::string& extras):Baseline(baseFile){
        load(extras);
        allrows.insert(allrows.end(),data.tasks.begin(),data.tasks.end());
        check(int(data.bank.size())*9<262144,"price fields");
    }
    static constexpr i64 tolerance=denominator/40;
    i64 biased(const Cell& a) { return value(a)+tolerance; }
    i64 rect(const Task& r, const Task& c) {
        i64 scores[144];int idx = 0;
        int h=pop(c.b)-6,g=6-pop(c.a),u=6-pop(r.a),v1=pop(r.b)-6;
        for(const Corner& w:patterns.cell){
            Mask a=r.word(w.i);
            Mask b=c.word(w.j^w.flip) ^ (w.flip? all:0);
            scores[idx++]=(w.i?u:v1)*((w.j^w.flip)?g:h)*biased({a,b,w.phase,r.id,w.x,w.y,c.id,w.s,w.t,w.flip});
        }
        i64 v=-inf;
        for(const auto&x:patterns.rectangles){
            i64 s=scores[x[0]]+scores[x[1]]+scores[x[2]]+scores[x[3]];
            v=std::max(v,s);
        }
        if(v>=0)publish(r,c,scores);
        return v;
    }

    void load(const std::string& path) {
        check(denominator%data.den==0,"conversion");
        for (auto& p : data.bank) for (auto& q : p.q) for (auto& x : q)
            x*=denominator/data.den;
        data.den=denominator;
        int first=int(data.bank.size());
        std::ifstream f(path);
        i64 unit;
        int groups, entries;
        f >> unit >> groups >> entries;
        check(f && unit==denominator && 1<=groups && groups<=custom &&
              entries==custom,"row header");
        for (int j=0; j<groups; ++j) {
            Profile p;
            for (int& x : p.mark) f>>x;
            for (int& x : p.extra) f>>x;
            check(bool(f),"mark data");
            p.simple=true;
            for (int k=0; k<3; ++k) {
                int x=p.mark[k], y=p.extra[k];
                check(-1<=x && x<24 && -1<=y && y<24,"row mark");
                if (x>=0 || y>=0) p.simple=false;
            }
            for (int i=0; i<9; ++i) {
                if (3<=i && i<6 && p.mark[i-3]<0) continue;
                if (i>=6 && p.extra[i-6]<0) continue;
                for (auto& x : p.q[i]) {
                    f>>x;
                    check(f && -4*unit<=x && x<=4*unit,"row price");
                }
            }
            if (p.q[1]!=p.q[0] || p.q[2]!=p.q[0]) p.simple=false;
            data.bank.push_back(p);
        }
        std::set<Pair> used;
        std::set<int> profiles;
        for (int j=0; j<entries; ++j) {
            Task t{};
            f >> t.a >> t.b >> t.id;
            check(f && t.a<count && t.b<count && kind(t.a,t.b)==0 && 0<=t.id && t.id<groups,"row block");
            check(used.emplace(t.a,t.b).second,"repeated block");
            profiles.insert(t.id);
            t.id+=first;
            allrows.push_back(t);
        }
        std::string junk;
        check(!(f>>junk) && f.eof() && int(profiles.size())==groups,"row data");
        check(data.bank.size()*9<262144,"cache fields");
        std::cout<<"profiles "<<groups<<" blocks "<<entries<<" column assignments "
                 <<data.tasks.size()<<" denominator "<<denominator<<std::endl;
    }

    // For a fixed first block and opponent word, optimize with the latter
    // at profile 10 and the first's central slot. Keep the feasible loads.
    struct Charged {
        alignas(64) Line q[2][3];
        std::array<Bits,size> strong{};
        int last=-1;
        i64 constant;
    };
    struct Prepared {
        alignas(64) Line change[2][2][3];
        bool marked=false;
        i64 upper[2]{};
    };
    struct Alternative {
        Line delta[2]{};
        int x=-1,y=-1,sx=0,sy=0;
    };
    struct Choices {
        std::vector<Alternative> options;
    };
    std::vector<std::array<Choices,6>> options;
    void alternatives(const Task& t){
        options.emplace_back();
        const Profile& p=data.bank[t.id];
        if(!fixed(p))return;
        for(int i=0;i<2;++i)for(int k=0;k<3;++k){
            int x=p.mark[k],y=p.extra[k];
            for(int h:{0,1})for(int g:{-1,1}){
                if(x<0&&h)continue;
                if(y<0&&g<0)continue;
                if(x==y&&x>=0&&2*h-1!=g)continue;
                Alternative a;
                a.x=x;a.y=(x==y?-1:y);a.sx=2*h-1;a.sy=g;
                for(int j=0;j<half;++j){
                    i64 u=p.q[k+3*h][j]+(y<0?0:g*p.q[k+6][j])-data.bank[id[10]].q[0][j];
                    u*=6-pop(t.word(i));
                    a.delta[0][j]=a.delta[1][half-1-j]=u;
                }
                options.back()[3*i+k].options.push_back(a);
            }
        }
    }
    static i64 constrained(const Line& a,const Choices& c,int e,int flip){
        i64 upper=-(i64(1)<<60);
        for(const auto& z:c.options){
            const auto& b=z.delta[e];
            i64 v=norm(a,b,flip);
            auto correct=[&](int x,int sign){
                if(x<0)return;
                int j=e?half-1-x:x;
                i64 load=flip?b[j]-a[j]:b[j]+a[j];
                v+=sign*load-std::abs(load);
            };
            correct(z.x,z.sx);
            correct(z.y,z.sy);
            upper=std::max(upper,v);
        }
        return upper;
    }
    int stage=-1;
    std::vector<Charged> allcells;
    std::vector<Prepared> prices;
    i64 expensive=0;
    static bool fixed(const Profile& p) {
        for (int i=0;i<3;++i) if(p.mark[i]>=0 || p.extra[i]>=0)return true;
        return false;
    }
    void prepare(){
        allcells.resize(count*8);
        for(auto t:allrows){
            alternatives(t);Prepared tmp;
            const auto&p=data.bank[t.id];
            tmp.marked=fixed(p);
            if(!tmp.marked)for(int i=0;i<2;++i)for(int k=0;k<3;++k){
                const int u=6-pop(t.word(i));
                i64 s=0,r=0;
                for(int j=0;j<half;++j){
                    i64 x=p.q[k][j]-data.bank[id[10]].q[0][j];
                    tmp.change[i][0][k][j]=u*x;
                    tmp.change[i][1][k][half-1-j]=u*x;
                    s+=std::abs(x);
                    r+=std::abs(p.q[k][j]-data.bank[id[9]].q[0][j]);
                }
                tmp.upper[1]=std::max(tmp.upper[1],s);
                tmp.upper[0]=std::max(tmp.upper[0],r);
            }
            prices.push_back(tmp);
        }
    }
    static constexpr i64 quantum=denominator/2;
    Charged* get0(const Task&t,Mask c,int f){
        auto *h=&allcells[8*c+4*f];
        // The guide depends only on the endpoint, phase and profile.
        if(h->last>=0){
            const Task& prev=allrows[h->last];
            if(prev.id==t.id && prev.word(f)==t.word(f))return h;
        }
        // Reversing a column exchanges the two pencils. In this table
        // the column charge is symmetric and the row uses slot one twice.
        Mask r=rev(c);
        if(r<c){
            auto a=get0(t,r,f);
            for(int z=0;z<4;++z){
                auto &b=h[z];
                auto &w=a[(z==0||z==3)?3-z:z];
                b.last=stage;
                b.constant=w.constant;
                for(int j=0;j<half;++j){
                    b.strong[j]=w.strong[j+half]<<half;
                    b.strong[j+half]=w.strong[j]>>half;
                }
                for(int k=0;k<3;++k){
                    b.q[0][k]=w.q[1][k];
                    b.q[1][k]=w.q[0][k];
                }
            }
            return h;
        }
        Mask a=t.word(f);
        int u=6-pop(a), v=6-pop(c);
        const auto&p=data.bank[t.id];
        for(int z=0;z<4;++z){
            auto &q=h[z];q.last=stage;
            auto mx=flow.maximum({a,c,z,t.id,1,1,id[10],0,0,0},data);
            q.constant=(4*u*v-24)*data.den+tolerance;
            i64 ub=q.constant;
            for(int e=0;e<2;++e)for(int j=0;j<half;++j){
                i64 y=flow.h[e*half+j];
                check(y%2==0,"even loads");
                ub+=std::abs(y/2);
                for(int k=0;k<3;++k)q.q[e][k][j]=y/2+u*(p.q[k][j]-p.q[1][j]);
            }
            check(mx+tolerance==ub,"central transfer");
            for(int j=0;j<size;++j){
                // q uses half the solver's load units. This mask
                // certifies room for one more transfer of size L/2.
                Bits b=0,s=flow.adj[j];
                while(s){
                    int l=low(s);
                    b|=Bits(flow.residual[j][l]>=2*quantum)<<l;
                    s&=s-1;
                }
                q.strong[j]=b;
            }
        }
        return h;
    }
    static inline i64 norm(const Line& a,const Line& b,int sign){
#if defined(__AVX512F__) && !defined(SCALAR)
        __m512i v=_mm512_setzero_si512();
        for(int h=0;h<half;h+=8){
            __m512i s=_mm512_loadu_si512(a.data()+h);
            __m512i t=_mm512_loadu_si512(b.data()+h);
            v=_mm512_add_epi64(v,_mm512_abs_epi64(sign?_mm512_sub_epi64(s,t):_mm512_add_epi64(s,t)));
        }
        return _mm512_reduce_add_epi64(v);
#else
        i64 s=0;
        for(int j=0;j<half;++j)s+=std::abs(sign?a[j]-b[j]:a[j]+b[j]);
        return s;
#endif
    }
    // Spend residual capacity along distinct arcs. Each strong arc
    // has capacity at least quantum in the half-load units used here.
    static i64 reroute(const Charged& q,const Corner& k,const Line& a,const Line& b){
        i64 load[size],drop=0;
        Bits src=0,dst=0;
        for(int h=0;h<half;++h){
            i64 x=load[h]=q.q[0][k.x][h]+(k.flip?-a[h]:a[h]);
            i64 y=load[h+half]=q.q[1][k.y][h]+(k.flip?-b[h]:b[h]);
            src|=Bits(x>0)<<h | Bits(y>0)<<(h+half);
            dst|=Bits(x<0)<<h | Bits(y<0)<<(h+half);
        }
        // No load ever changes sign. An ordered arc is charged at
        // most once, and its reverse cannot be used in this pass.
        while(src){
            int i=low(src);src&=src-1;
            Bits out=q.strong[i]&dst;
            while(out){
                int j=low(out);out&=out-1;
                i64 z=std::min(quantum,std::min(load[i],-load[j]));
                drop+=z;
                load[i]-=z;
                load[j]+=z;
                if(!load[j])dst &= ~bit(j);
                if(!load[i])break;
            }
        }
        return 2*drop;
    }
    // For each symmetric guide k use its one-word bounds. Replacing
    // it by an unmarked column profile costs at most two times the
    // largest L1 distance, per unit of population deviation.
    i64 reference[2][count]{};
    i64 skipped=0;
    bool screen(const Task& t,const Task& c,int j)const{
        if(prices[j].marked)return false;
        for(int k:{0,1}){
            const auto& q=reference[k];
            auto w=std::max(q[c.a]+q[c.b],q[all^c.a]+q[all^c.b]);
            if(w+240*(pop(t.b)-pop(t.a))*prices[j].upper[k]<0)return true;
        }
        return false;
    }
    // Reuse feasible transfers for 144 corner bounds. If a rectangle
    // might be nonnegative, compute exact maxima until it is settled.
    i64 easy(const Task&t,const Task&c,int i,int j){
        auto&p=prices[j];
        if(prices[i].marked)return inf;
        // A strict upper bound on an integer gives at most -1.
        if(screen(t,c,j)){++skipped;return -1;}
        Charged* tab[2][2][2];
        for(int x=0;x<2;++x)for(int y=0;y<2;++y)for(int z=0;z<2;++z)
            tab[x][y][z]=get0(t,c.word(y^z)^(z?all:0),x);
        i64 v[144];
        int u=6-pop(t.a),w=pop(t.b)-6,g=6-pop(c.a),h=pop(c.b)-6;
        int a=0;
        for(auto &k:patterns.cell){
            int y=k.j^k.flip;
            const auto& q=tab[k.i][k.j][k.flip][k.phase];
            auto& z=p.change[y];
            i64 value;
            if(p.marked){
                value=q.constant+constrained(q.q[0][k.x],options[j][3*y+k.s],0,k.flip)
                                +constrained(q.q[1][k.y],options[j][3*y+k.t],1,k.flip);
            }else value=q.constant+norm(q.q[0][k.x],z[0][k.s],k.flip)
                                +norm(q.q[1][k.y],z[1][k.t],k.flip);
            v[a++]=value*(y?g:h)*(k.i?u:w);
        }
        i64 m=-inf;
        bool got[144]{};
        bool more=false;
        bool moved[144]{};
        for(const auto&s:patterns.rectangles){
            i64 d=v[s[0]]+v[s[1]]+v[s[2]]+v[s[3]];
            if(d>=0&&!p.marked){
                for(int l:s)if(!moved[l]){
                    const auto& k=patterns.cell[l];
                    int y=k.j^k.flip;
                    auto &z=p.change[y];
                    auto &q=tab[k.i][k.j][k.flip][k.phase];
                    i64 sub=(k.i?u:w)*(y?g:h)*reroute(q,k,z[0][k.s],z[1][k.t]);
                    d-=sub;v[l]-=sub;moved[l]=true;
                    if(d<0)break;
                }
            }
            if(d>=0){
                more=true;
                for(int l:s)if(!got[l]){
                    const auto& k=patterns.cell[l];
                    int y=k.j^k.flip;
                    Mask b=c.word(y) ^ (k.flip?all:0);
                    i64 r=(k.i?u:w)*(y?g:h)*biased({t.word(k.i),b,k.phase,t.id,k.x,k.y,c.id,k.s,k.t,k.flip});
                    check(r<=v[l],"upper");
                    d+=r-v[l];v[l]=r;got[l]=true;
                    if(d<0)break;
                }
            }
            m=std::max(m,d);
        }
        expensive+=int(more);
        return m;
    }
    // Upper bounds using the two endpoint words with one common
    // opposite word. The opposite profile is symmetric and slot-free.
    i64 naive=0,exact=0,hits=0,handled=0,called=0;
    Line difference[2][13]{};
    i64 trial(const Task& t,Mask c,int k){
        i64 top=-inf;int bits=0;
        for(auto& x:cases){
            auto a=biased({t.a,c,x[0],t.id,x[2],2-x[3],id[k],0,0,0});
            auto b=biased({t.b,c,x[1],t.id,x[4],2-x[5],id[k],0,0,0});
            i64 h=(pop(t.b)-6)*a+(6-pop(t.a))*b;
            top=std::max(top,h);
            if(h>=0)bits|=1<<int(&x-cases);
        }
        if(pop(c)==6&&k==9&&top>=0)singleOut(t,c,bits);
        ++exact;
        return top;
    }
    i64 proposal(const Task& t,Mask c,int k){
        auto f=get0(t,c,0),g=get0(t,c,1);
        auto &d=difference[k-9][pop(c)];
        auto key=[&](const Charged& p,int x,int y){
            return p.constant+norm(p.q[0][x],d,0)+norm(p.q[1][2-y],d,0);
        };
        i64 top=-inf;
        for(auto& x:cases){
            i64 h=(pop(t.b)-6)*key(f[x[0]],x[2],x[3])+(6-pop(t.a))*key(g[x[1]],x[4],x[5]);
            top=std::max(top,h);
        }
        ++naive;
        return top;
    }
    std::vector<unsigned char> allow;
    bool permitted[2][count]{};
    void makePairs(){
        allow.resize(count*count);
        for(Mask a=0;a<count;++a)if(pop(a)<6)
        for(Mask b=0;b<count;++b)if(pop(b)>6){
            int k=kind(a,b);
            if(k==9||k==10)for(bool flip:{false,true}){
                Mask r=flip?dual(b):canon(a),s=flip?dual(a):canon(b);
                allow[r*count+s]|=1<<(k-9);
                permitted[k-9][r]=permitted[k-9][s]=true;
            }
        }
        for(int k:{9,10})for(int p=0;p<=12;++p)for(int j=0;j<half;++j){
            const auto& a=data.bank[id[k]].q[0];
            const auto& b=data.bank[id[10]].q[0];
            check(a[j]==a[half-1-j],"symmetric");
            difference[k-9][p][j]=(6-p)*(a[j]-b[j]);
        }
    }
    void defaults(const Task& t,int k,bool marked){
        i64 q[count]{};
        bool final[count]{};
        std::vector<std::pair<i64,Mask>> high;
        i64 l=-inf,r=-inf;
        auto refine=[&](Mask a){
            if(final[a])return;
            int e=std::abs(6-pop(a));
            i64 z=trial(t,a,k)*(e?60/e:1);
            check(z<=q[a],"proposed upper");
            q[a]=z;final[a]=true;
            if(e&&!marked)reference[k-9][a]=reference[k-9][rev(a)]=z;
        };
        for(Mask a:opp){
            int u=pop(a)-6;
            if(!u && k!=9)continue;
            int g=u?60/std::abs(u):1;
            q[a]=g*(marked?trial(t,a,k):proposal(t,a,k));
            if(u&&!marked)reference[k-9][a]=reference[k-9][rev(a)]=q[a];
            if(u&&!permitted[k-9][a])continue;
            final[a]=marked;
            if(!u){
                if(q[a]>=0)refine(a);
                check(q[a]<=(pop(t.b)-pop(t.a))*tolerance,"single");
            }else if(u<0) l=std::max(l,q[a]);
            else r=std::max(r,q[a]);
        }
        if(l+r<0)return;
        for(Mask b:lo)if(permitted[k-9][dual(b)]&&l+q[dual(b)]>=0)
            high.emplace_back(q[dual(b)],dual(b));
        std::sort(high.rbegin(),high.rend());
        for(Mask a:lo)if(permitted[k-9][a]&&q[a]+r>=0)for(auto [z,b]:high){
            if(z+q[a]<0)break;
            if(q[a]+q[b]<0||!(allow[a*count+b]&(1<<(k-9))))continue;
            ++hits;
            refine(a);
            if(q[a]+q[b]>=0)refine(b);
            if(q[a]+q[b]>=0){
                // Expand all permitted orientations and use the exact
                // corner optimizer before adding an edge to the list.
                std::set<Pair> seen;
                for(bool flip:{false,true}){
                    Mask w=flip?all^b:a,v=flip?all^a:b;
                    for(Mask x:{w,rev(w)})for(Mask y:{v,rev(v)}){
                        if(kind(x,y)!=k||!seen.emplace(x,y).second)continue;
                        i64 H=rect(t,{x,y,id[k]});
                        if(H>144*tolerance)std::cout<<"fail "<<t.a<<" "<<t.b<<" "<<a<<" "<<b<<" "<<x<<" "<<y<<" "<<k<<" "<<H<<std::endl;
                        check(H<=(pop(t.b)-pop(t.a))*(pop(y)-pop(x))*tolerance,"default pair");
                    }
                }
            }
        }
    }
    void testPair(const Task& t,int i,int j,bool compare){
        const auto& c=allrows[j];
        i64 v=easy(t,c,i,j);
        if(v==inf||compare||v>=0){
            i64 w=rect(t,c);
            check(v>=w,"pair upper");
            v=w;
            ++called;
        }
        if(v>144*tolerance)std::cout<<"edge "<<t.a<<" "<<t.b<<" "<<c.a<<" "<<c.b<<" "<<v<<std::endl;
        check(v<=(pop(t.b)-pop(t.a))*(pop(c.b)-pop(c.a))*tolerance,"weighted rectangle");
        ++handled;
    }
    void verifyRows(int a,int b,bool fast){
        const int m=int(allrows.size());
        check(m==custom+328 && 0<=a&&a<b&&b<=m,"range");
        makePairs();
        prepare();
        for(int i=a;i<b;++i){
            const auto&t=allrows[i];
            stage=i;
            if(i==a || allrows[i-1].id!=t.id || cache.size()>900000)cache.clear();
            defaults(t,9,prices[i].marked);
            defaults(t,10,prices[i].marked);

            // The 328 earlier profiles come last. Use them on the
            // second axis whenever exactly one axis has such a profile.
            if(i<custom)for(int j=custom;j<m;++j)testPair(t,i,j,fast||i<4);
            for(int j=i<custom?0:custom;j<=i;++j)testPair(t,i,j,fast||i<4);
            if(i%200==199||i==b-1||i==a)
                std::cout<<"total "<<i+1<<" proposals "<<naive<<" exact "<<exact<<" hits "<<hits
                         <<" pairs "<<handled<<" refined "<<expensive<<" direct "<<called
                         <<" values "<<flow.attain<<" branches "<<flow.branches
                         <<" skipped "<<skipped<<" routes "<<flow.scans<<std::endl;
        }
        const i64 rest=b<=custom?b*328LL:(m-b)*1LL*custom;
        check(a==0 && b<=m && handled==(b+1LL)*b/2+rest,"rectangle count");
        std::cout<<"[CERTIFIED] custom rows "<<a<<" through "<<b-1<<" pairs "<<handled<<std::endl;
    }
    // [CERTIFIED] Emit one projected transition family at a time.
    std::map<Pair,int> specialIDs;
    Task assignment(Mask a,Mask b)const{
        check(a<count && b<count,"word");
        if(a==b){check(pop(a)==6 && canon(a)==a,"singleton");return {a,b,0};}
        check(pop(a)<6 && pop(b)>6,"pair");
        int k=kind(a,b);
        return {a,b,k>=9?id[k]:specialIDs.at({a,b})};
    }
    std::set<Bits> solutions(const Cell& w,i64 budget){
        i64 expected=value(w);
        flow.collecting=true;
        flow.threshold=expected-budget;
        flow.cuts.clear();
        check(flow.maximum(w,data)==expected && !flow.cuts.empty(),"projections");
        flow.collecting=false;
        return flow.cuts;
    }
    void probe(Mask a,Mask b,Mask c,Mask d,int expected){
        Task r=assignment(a,b),t=assignment(c,d);
        int received=0;
        std::set<std::vector<Bits>> lines;
        auto emit=[&](const Cell& x,const Cell& y,i64 sx,i64 sy){
            std::array<int,6> p{x.phase,y.phase,x.sum,2-x.diff,y.sum,2-y.diff};
            int tag=-1;
            for(int k=0;k<13;++k)
                if(std::equal(p.begin(),p.end(),cases[k]))tag=k;
            check(tag>=0,"template");
            received|=1<<tag;
            auto left=solutions(x,sx),right=solutions(y,sy);
            std::vector<Bits> line{Bits(tag),left.size(),right.size()};
            line.insert(line.end(),left.begin(),left.end());
            line.insert(line.end(),right.begin(),right.end());
            lines.insert(line);
        };
        int u=6-pop(a),v=pop(b)-6;
        if(c==d){
            for(const auto& q:cases){
                Cell x{a,c,q[0],r.id,q[2],2-q[3],0,0,0,0};
                Cell y{b,c,q[1],r.id,q[4],2-q[5],0,0,0,0};
                i64 z=v*value(x)+u*value(y);
                check(z<=0,"singleton score");
                i64 interest=z+tolerance*(u+v);
                if(interest>=0)emit(x,y,interest/v,interest/u);
            }
        }else{
            Cell cells[144]{};
            i64 w[144]{},den[144]{};int j=0;
            for(const Corner& q:patterns.cell){
                Mask col=t.word(q.j^q.flip)^(q.flip?all:0);
                cells[j]={r.word(q.i),col,q.phase,r.id,q.x,q.y,t.id,q.s,q.t,q.flip};
                den[j]=(q.i?u:v)*((q.j^q.flip)?6-pop(c):pop(d)-6);
                w[j]=den[j]*value(cells[j]);
                ++j;
            }
            std::map<std::pair<int,int>,i64> done;
            for(const auto& s:patterns.rectangles){
                i64 z=w[s[0]]+w[s[1]]+w[s[2]]+w[s[3]];
                check(z<=0,"rectangle score");
                i64 interest=z+tolerance*(u+v)*(pop(d)-pop(c));
                if(interest<0)continue;
                for(int k:{0,1}){
                    i64& old=done[{s[k],s[k+2]}];
                    old=std::max(old,interest);
                }
            }
            for(auto [ij,z]:done){
                int i=ij.first,k=ij.second;
                emit(cells[i],cells[k],z/den[i],z/den[k]);
            }
        }
        check(received==expected,"template mask");
        for(const auto& line:lines){
            std::cout<<"P "<<a<<" "<<b<<" "<<c<<" "<<d;
            for(auto v0:line)std::cout<<" "<<v0;
            std::cout<<"\n";
        }
    }
    void project(){
        check(data.den==40*tolerance,"scale");
        for(const auto& t:allrows)check(specialIDs.emplace(Pair{t.a,t.b},t.id).second,"row id");
        int m=0;
        std::cin>>m;
        check(std::cin && m>0 && m<1000000,"count");
        std::set<std::array<Mask,4>> done;
        for(int j=0;j<m;++j){
            Mask a,b,c,d;
            int tag=0;
            std::cin>>a>>b>>c>>d>>tag;
            check(std::cin && a!=b && done.insert({a,b,c,d}).second && tag>0 && tag<8192,"record");
            probe(a,b,c,d,tag);
            if(cache.size()>900000)cache.clear();
        }
        std::string rest;
        check(!(std::cin>>rest) && std::cin.eof(),"extra data");
    }
};
}
int main(int argc,char**argv){
    check(argc==4,"usage");
    std::string mode=argv[3];
    if(mode=="baseline"){
        Baseline job(argv[1]);
        job.verify();
    }else{
        Extended job(argv[1],argv[2]);
        if(mode=="project")job.project();
        else if(mode=="verify")job.verifyRows(0,Baseline::custom+328,false);
        else if(mode=="fast")job.verifyRows(0,12,true);
        else check(false,"mode");
    }
}
