/- Discrete clips, integer rounding, quadratic losses and the finite catalogue. -/
namespace Local

def army (n : Int) := 7*n*n/48

theorem split (n : Int) (h : n % 2 = 0) :
    ∃ k r : Int, n = 12*k+2*r ∧ 0 ≤ r ∧ r < 6 := by
  exact ⟨n/12, n%12/2, by omega⟩

theorem floor (n m : Int) (ev : n % 2 = 0) (le : 48*m ≤ 7*n*n+18) :
    m ≤ army n := by
  obtain ⟨k,r,rfl,a,b⟩ := split n ev
  have sq : 7*(12*k+2*r)*(12*k+2*r) = 48*(21*k*k+7*k*r)+28*(r*r) := by grind
  unfold army
  rw [sq] at le ⊢
  have z : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
  rcases z with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem parity (i j : Int) : (i+j+1)%2+(i-j)%2=1 := by omega

theorem indices (n i j : Int) (lo : 0 ≤ i) (hi : i < n)
    (left : 0 ≤ j) (right : j < n) :
    0 ≤ (i+j+1)/2 ∧ (i+j+1)/2 < n ∧
    n ≤ (3*n+i-j)/2 ∧ (3*n+i-j)/2 < 2*n := by omega

theorem force (n i j : Int) (hi : i < n) (right : j < n)
    (lo : 0 ≤ i) (left : 0 ≤ j) :
    (7*n ≤ 4*(i+j+1) → 3*n ≤ 4*i ∧ 3*n ≤ 4*j) ∧
    (4*(i+j+1) ≤ n → 4*(i+1) ≤ n ∧ 4*(j+1) ≤ n) ∧
    (15*n < 28*(i-j) → n/2+n/28 ≤ i) := by omega

theorem slots (n e : Int) (small : 0 < n) (budget : 0 ≤ e) (close : 100*e ≤ n) :
    e ≤ n/100 ∧ 0 < n-2*e ∧ (e=0 ∨ 100 ≤ n) ∧
    (n < 100 ∨ (100 ≤ n ∧ n < 512) ∨ (512 ≤ n ∧ n < 3400) ∨ 3400 ≤ n) := by omega

theorem subsets (n j t e : Int) (nd : 0 ≤ t)
    (cap : e = n/100) (sub : n < 512) (lo : t-e ≤ j) (up : j ≤ e-t) :
    0 ≤ e-t-j ∧ e-t-j ≤ 10 ∧ t ≤ 5 := by omega

open Std Lean.Grind
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]

theorem sq (x : R) : 0≤x*x := by
  by_cases h : 0≤x
  · exact OrderedRing.mul_nonneg h h
  · exact OrderedRing.mul_nonneg_of_nonpos_of_nonpos (by grind) (by grind)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem arc (s d u v : R) :
    u*s*d+v*(1-s)*(1-d)=v+u*s-v*d-(u+v)*s*(1-d) := by grind

theorem intersection (x y a b : R) (cross : x+y≤a+b) (cap : b≤y) : x≤a := by grind

theorem compatible (x y a b w : R) (cross : x+y≤a+b)
    (left : b+w≤x) (right : a+w≤y) (pos : 0≤w) : w=0 := by grind

theorem tilt (n e j z a : R) (size : 0<n) (far : 100*e≤n)
    (charge : j≤e) (lo : n-2*e≤z) (id : a*z=2*j) : a≤1/49 := by
  apply Classical.byContradiction
  intro h
  have := OrderedRing.mul_pos (show 0<a-1/49 by grind) (show 0<z by grind)
  grind

theorem cost (p r n u v z : R) (c : p+r≤z) (a : 0≤p) (b : 0≤r)
    (h : n≤v) (t : 2*u≤v) (g : 0≤v) : n*p+2*u*r≤v*z := by
  have := OrderedRing.mul_le_mul_of_nonneg_right h a
  have := OrderedRing.mul_le_mul_of_nonneg_right t b
  have := OrderedRing.mul_le_mul_of_nonneg_left c g
  grind

theorem pinned (x y j e t : R) (id : y-x=j) (le : x+y≤e-t) :
    2*x≤e-t-j := by grind

theorem pinPrice (a z β d : R) (zd : 0<z) (az : a*z=β*d)
    (sgn : (0≤β ∧ d≤z) ∨ (β≤0 ∧ z≤d)) : a≤β := by
  apply Classical.byContradiction
  intro l
  have := OrderedRing.mul_pos (show 0<a-β by grind) zd
  rcases sgn with h | h
  · have := OrderedRing.mul_le_mul_of_nonneg_left h.2 h.1
    grind
  · have := OrderedRing.mul_le_mul_of_nonneg_left h.2 (show 0≤-β by grind)
    grind

theorem line (n a g b e : R) (margin : n*a≤256*(-g*a-b))
    (pos : 0<a) (cost : 2*e*a≤b) : g/2+e≤ -n/512 := by
  apply Classical.byContradiction
  intro h
  have := OrderedRing.mul_pos (show 0<g/2+e+n/512 by grind) pos
  grind

theorem strictLine (a m d gain : R) (pos : 0<a)
    (margin : a*d<12*m) (payment : m≤4*a*gain) : d/48<gain := by
  apply Classical.byContradiction
  intro h
  have := OrderedRing.mul_le_mul_of_nonneg_left (show gain≤d/48 by grind) (show 0≤a by grind)
  grind

-- Two directed budgets of size b, with f far additions.
theorem timeCost (b f a x s c : R) (y : 0≤f) (z : f≤b)
    (m : a≤b) (n : x≤2*b-f) (u : 1≤133*c) (v : 1+s≤135*c) :
    a+s*f≤(137*b-2*x)*c := by
  have := OrderedRing.mul_nonneg (show 0≤133*c-1 by grind) (show 0≤b-f by grind)
  have := OrderedRing.mul_nonneg (show 0≤135*c-1-s by grind) y
  have := OrderedRing.mul_nonneg (show 0≤c by grind) (show 0≤2*b-f-x by grind)
  grind

theorem directedTilt (n j z a : R) (i : 0<n)
    (small : 137*j≤n) (bound : 137*z≥133*n) (id : a*z=2*j) :
    a≤2/133 := by
  apply Classical.byContradiction
  intro h
  have := OrderedRing.mul_pos (show 0<a-2/133 by grind) (show 0<z by grind)
  grind

theorem bonusRanges (n a : R) (size : 400≤n)
    (p : a≤n/97 ∨ (694≤n ∧ a≤n/76) ∨ (70000≤n ∧ a≤2*n/135)) :
    a≤2*n/135 := by
  rcases p with h|h|h <;> grind

theorem endBands (n a : R) (size : 70000≤n) (p : 133*a≤n) :
    4*a+1≤n/30 ∧ 6*a+2≤n/20 ∧ 2*a+2/3≤n/60 := by grind

theorem tail (n v : R) (lo : 0≤n) (b : v≤n/100) : 50*v/49≤n/90 := by grind

-- Each maximum is taken on one time interval. The sum of the
-- individual upper bounds is the output of the finite comparison.
theorem average (n u v : R) (s : 70000≤n)
    (a : 420*u≤ -24*n) (b : 24*v≤u+24*250/49) :
    v≤ -n/512 := by grind


-- The last two ranges of sums use overlapping sets of differences.
theorem middleCells (n u d : R) (lo : 400≤n)
    (a : n/4≤u) (b : u<3*n/4) :
    (u≤19*n/40 → 19*n/40<d → d<21*n/40 →
     n<n+u+d ∧ n+u+d<2*n ∧ n/2+1<n+u-d ∧ n+u-d<n) ∧
    (19*n/40<u → 7*n/40<d →
     ((u≤29*n/40 ∧ d<11*n/40) ∨ d<n/4) →
     n<n+u-d ∧ n+u-d<2*n ∧ 3*n/2+1<n+u+d ∧ n+u+d<2*n) := by grind

theorem distribute (n a : R) (lo : 400≤n)
    (p : a≤n/97 ∨ (694≤n ∧ a≤n/76) ∨ (70000≤n ∧ a≤2*n/135)) :
    ∃ x y z b : R, a≤n/40-1 ∧ a≤n/20-1 ∧ a≤3*n/80-1 ∧
      9*n/80+1≤x*(n/40-1) ∧ n/8+1≤y*(n/20-1) ∧
      n/80+1≤z*(3*n/80-1) ∧ (1+x)*a≤n/12 ∧ (1+y+z)*a≤b ∧
      b≤2*n/35 ∧ 8*a+15<2*(7*n/40-2*b) ∧ 7*n/40-2*b≤7*n/100 := by
  rcases p with h|h|h
  · exact ⟨21/4,3,1/2,n/19,by grind⟩
  · exact ⟨5,261/100,39/100,n/19,by grind⟩
  · exact ⟨23/5,251/100,17/50,2*n/35,by grind⟩

-- If r of the b eligible differences are white, whitening this sum
-- adds at most a-(b-r). It suffices to pay a*r/b for that sum.
theorem assign (a b r : R) (i : a≤b) (j : r≤b) :
    b*(a-(b-r))≤a*r := by
  have := OrderedRing.mul_nonneg (show 0≤b-a by grind) (show 0≤b-r by grind)
  grind

theorem longPrefix (n a t z w b : R) (lo : 400≤n) (u : a≤2*n/135)
    (l : 9*n/50≤t) (h : t≤n/4+1/2) (i : 9*n/20≤z) (j : z≤13*n/20)
    (white : w≤n/4-t+2) (black : n/10-1≤b) :
    (2*a<3*z-n-t ∧ a<3*n/4-z ∧ 2*a<n-z-t) ∧
    (19*n/40≤z → z≤21*n/40 →
      n/6<3*z-n-t ∧ n/12<3*n/4-z ∧ n/6<n-z-t) ∧ w+a<b := by grind

theorem middlePrefix (n a t w b r p q l : R) (u : 8*a+15<2*l)
    (x : 3*r=n-t-2*a) (y : 3*p=n+t+2*a)
    (extra : q≤2+2*(t-l)/3)
    (white : w≤1+a+(n/2-(t-1)-r)/2+1/2+q)
    (black : (n/2+(t-1)-p)/2-1/2≤b) : w+a<b := by grind

theorem noExtra (n a t b : R) (lo : 400≤n) (u : a≤2*n/135) (h : t≤9*n/50) :
    n/4<(n-t-2*a)/3 ∧ (n+t+n/6)/3<19*n/40 ∧
    t+2*b-7*n/40=t-(7*n/40-2*b) ∧
    3*(11*n/40)-(n-t-2*b)=t-(7*n/40-2*b) := by grind

-- Grid correction for the ramp of slope 3/2 at either outer switch.
theorem ramp (x r : R) (a : 0≤x) (b : x≤2) (h : r=1 ∧ 2≤3*x ∨ r=3*x/2 ∧ 3*x≤2) :
    -1/2≤r-(1+x)/2 ∧ r-(1+x)/2≤1/6 := by grind

theorem shortPrefix (n v a t r p w b : R) (i : t=v+1)
    (x : 3*r=n-t-2*a) (y : 3*p=n+t+2*a)
    (white : w≤a+(n/2-v-r)/2+1/6)
    (black : (n/2+v-p)/2-1/6≤b) (g : b<w+a) :
    v<4*a+1 ∧ t+2*a<6*a+2 := by grind

theorem bands (n a : R) (lo : 400≤n) (u : a≤n/98) :
    4*a+1≤n/24+1 ∧ 6*a+2≤n/16+2 ∧ 2*a+2/3≤n/48+1 := by grind

theorem largeBands (n a : R) (lo : 3400≤n) (u : a≤n/97) :
    4*a+1≤4*n/93 ∧ 6*a+2≤6*n/93 ∧ 2*a+2/3≤2*n/93 ∧
    a≤n/93 ∧ n/512 < n*(311/60760)-5*(50/49) := by grind


theorem middle (n : R) (lo : 100≤n) :
    n/8+5+n/200 ≤ 9*n/50 ∧ 12*n/93+1+n/200 ≤ 9*n/50 := by grind

theorem combine (u v : R) :
    16*v*v/9+(u+2*v/3)*(u+2*v/3)/2+(-u+2*v)*(-u+2*v)/2 =
    u*u-4*u*v/3+4*v*v := by grind

theorem prices (p q : R) (id : p+q=1) (a : 24/49≤p) (b : 24/49≤q) :
    p*p+q*q≤25/49 := by
  have := OrderedRing.mul_nonneg (show 0≤p-24/49 by grind) (show 0≤q-24/49 by grind)
  have h1 : (p+q)*(p+q)=1 := by rw [id]; grind
  grind

theorem outer (a c h p q m : R) (s : p*p+q*q≤25/49)
    (mom : a*a+c*c+h*h≤m) :
    p*h*a+q*h*c ≤ 5*m/14 := by
  have := OrderedRing.mul_le_mul_of_nonneg_right s (sq h)
  have := sq (5*a-7*p*h)
  have := sq (5*c-7*q*h)
  grind

theorem moment (x y z u m : R) (a : 24*m/49≤x) (b : y≤2*m/49)
    (c : z≤m/49) (d : u≤5*m/14) :
    m/14≤x-y-z-u := by grind

-- A window with positive and negative changes a,b has disagreement a+b.
-- Its first moment is at least (a*a+b*b)/2 and equals z*z/2+m.
theorem oneWindow (a b z m : R) (x : z=a-b ∨ z=b-a)
    (h : a*a+b*b≤z*z+2*m) : (a+b)*(a+b)≤z*z+4*m := by
  rcases x with r|r <;> subst z <;> grind

theorem diagonal (a b c d : R) :
    (a+b+c+d)*(a+b+c+d)≤50*(a*a/11+b*b/10+c*c/19+d*d/10) := by
  have := sq (10*a-11*b)
  have := sq (19*a-11*c)
  have := sq (10*a-11*d)
  have := sq (19*b-10*c)
  have := sq (b-d)
  have := sq (10*c-19*d)
  grind

theorem nearBound (a b c d h i j k u v w x g : R)
    (i0 : 0≤u) (i1 : 0≤v) (i2 : 0≤w) (i3 : 0≤x)
    (s0 : a*a≤h*h+4*u) (s1 : b*b≤i*i+4*v)
    (s2 : c*c≤j*j+4*w) (s3 : d*d≤k*k+4*x)
    (form : 50*(h*h/11+i*i/10+j*j/19+k*k/10)≤750*g) :
    (a+b+c+d)*(a+b+c+d)≤750*(g+(u+v+w+x)/14) := by
  have := diagonal a b c d
  grind


theorem far (x y f n : R) (e : x=y+f) (a : 0≤f) (b : 137*x≤2*n) :
    x*x≤y*y+4*n*f/137 := by
  subst x
  have := OrderedRing.mul_le_mul_of_nonneg_right b a
  have := sq f
  grind

theorem comparison (e d n f u t : R)
    (before : u+d*d/750+n*f/1024≤t+3/8) (z : 0≤n*f)
    (diff : e*e≤d*d+4*n*f/137) : u+e*e/750 ≤ t+3/8 := by grind

theorem weight (m w b p : R) (a : 0≤p) (c : p≤1) (i : m≤w) (j : m≤b) :
    m ≤ p*w+(1-p)*b := by
  have := OrderedRing.mul_le_mul_of_nonneg_left i a
  have := OrderedRing.mul_le_mul_of_nonneg_left j (show 0≤1-p by grind)
  grind

theorem equalityRadius (e v t : R) (h : v+e*e/750≤t+3/8) (l : t-7/12≤v) :
    e*e≤719 := by grind

theorem weightedDistance (d x m f n t v : R)
    (le : d≤x*x/2+m+n*f/2) (a : 0≤m)
    (b : v+x*x/750+m/14+n*f/1024≤t+3/8) :
    v+d/512≤t+3/8 := by
  have := sq x
  grind

theorem radius (e : Int) (b : e*e≤719) : e≤26 := by
  by_cases h : 27≤e
  · have := Int.mul_nonneg (show 0≤e-27 by omega) (show 0≤e+27 by omega)
    grind
  · omega

theorem preliminary (m x f : R) (le : m/14+x*x/750+f≤23/24)
    (a : 0≤m) (b : f=0 ∨ 1≤f) : f=0 ∧ m<14 ∧ x<28 := by
  have := sq x
  have := sq (x-28)
  grind

theorem farWinner (n f : R) (size : 1024≤n) (a : 1≤f) : 1≤n*f/1024 := by
  have := OrderedRing.mul_le_mul_of_nonneg_left a (show 0≤n by grind)
  grind

theorem overlap (a b p q h : R) (ka : 0≤a) (kb : 0≤b) (kh : 0≤h)
    (total : h+a+b≤2) (x : p≤25/49) (y : q≤25/49) : p*h*a+q*h*b≤25/49 := by
  have := OrderedRing.mul_le_mul_of_nonneg_right x (OrderedRing.mul_nonneg kh ka)
  have := OrderedRing.mul_le_mul_of_nonneg_right y (OrderedRing.mul_nonneg kh kb)
  have := OrderedRing.mul_le_mul_of_nonneg_right total kh
  have := sq (h-1)
  grind

theorem shortMoment (m : R) (h : 3*m/7≤23/24+25/49) : m<4 := by grind

theorem separation (x y n : R) (a : 100*x≤n) (b : y≤13) (size : 100≤n)
    (small : 300≤n ∨ (x≤2 ∧ y≤3)) :
    x+y < n/16-1 ∧ x+y < 23*n/372 := by grind

theorem tightForm (q m : R) (a : 2≤m) (b : 3*m/7+q/35≤23/24) : q<4 := by grind

theorem momentGap (j q a z : R) (lo : 0<z) (nonneg : 0≤a) (tilt : a*z=2*j)
    (charge : 2*j*j≤3*q) (size : 294≤z ∨ j=0) :
    163/168≤1-7*a+q/35 := by
  have v : 294*a≤2*j := by
    rcases size with h | h
    · have := OrderedRing.mul_le_mul_of_nonneg_right h nonneg
      grind
    · by_cases k : 0<a
      · have := OrderedRing.mul_pos k lo
        grind
      · grind
  have := sq (4*j-5)
  grind

theorem atMostOne (m a q : R) (k : a≤1/49) (gap : 163/168≤1-7*a+q/35)
    (le : ((1-a)/2-3*a)*m+q/35 ≤ 23/24) : m<2 := by
  apply Classical.byContradiction
  intro h
  have := OrderedRing.mul_le_mul_of_nonneg_right (show 2≤m by grind)
      (show 0≤(1-a)/2-3*a by grind)
  grind

-- From the winning score to the catalogue.

theorem budget (x m : R) (h : 0≤x) (j : 0≤m)
    (l : x/35+3*m/7≤23/24) : x≤805/24 ∧ m<3 := by grind

theorem smallCharge (j : Int) (h : 16*j*j ≤ 805) : -7≤j ∧ j≤7 := by
  by_cases t : j≥8
  · have := Int.mul_nonneg (show 0≤j-8 by omega) (show 0≤j+8 by omega)
    grind
  by_cases b : j≤ -8
  · have := Int.mul_nonneg (show 0≤ -j-8 by omega) (show 0≤ -j+8 by omega)
    grind
  omega

theorem narrow (n r : R) (j : 694≤n) (b : r≤n/98) :
    2<n/76-r ∧ 4*n/76+1≤n/18 ∧ 6*n/76+2≤n/12 ∧ 2*n/76+2/3≤n/36 ∧
    n/6+1+n/200≤9*n/50 ∧ n/100+1≤n/48 ∧ 680≤n-2*n/100 := by grind

theorem shifts (n u z p : R) (h : 694≤n) (a : 49*n/50≤z)
    (b : 24/49≤p) (e : p*z*u≤14*n/100) : u<1/3 := by
  have d := OrderedRing.mul_le_mul_of_nonneg_right b (show 0≤z by grind)
  apply Classical.byContradiction
  intro g
  have := OrderedRing.mul_le_mul_of_nonneg_left (show 1/3≤u by grind)
      (show 0≤p*z by grind)
  grind

theorem radii (h a b c : R) (r : -7≤h ∧ h≤7) (s : -6≤a ∧ a≤6)
    (t : -12≤b ∧ b≤12) (p : -6≤c ∧ c≤6) :
    -8<(-h+2*a+b+2*c)/6 ∧ (-h+2*a+b+2*c)/6<8 ∧
    -31≤h+a-b+c ∧ h+a-b+c≤31 ∧ -24≤2*a-2*c ∧ 2*a-2*c≤24 := by grind

theorem two (a b : R) (p : 24/49≤a) (q : 24/49≤b) : 23/24<a+b := by grind

theorem outerChoice (x y z p : R) (f : -1/3≤z-y ∧ z-y≤1/3)
    (h : 3≤x-y) (j : 24/49≤p) : 23/24<p*(x-z) := by
  have := OrderedRing.mul_le_mul_of_nonneg_left (show 8/3≤x-z by grind)
      (show 0≤p by grind)
  grind

theorem whiteSum (s k t l x : R)
    (a : k+7≤s) (b : x≤t+2) (c : l≤k-2*t+1/3) :
    1≤(s-2*x-1)-l := by grind

theorem blackSum (s k u r x : R)
    (a : s≤k-7) (b : u-3-1/3≤x) (c : k-2*u-1/3≤r) :
    1≤r-(s-2*x-1) := by grind

theorem alternative (p x : R) (a : 24/49≤p) (h : 1≤x) :
    24/49≤p*x := by
  have := OrderedRing.mul_le_mul_of_nonneg_left h (show 0≤p by grind)
  grind

theorem sumPositions (n s t u x d : R)
    (h : 694≤n) (a : n-n/18≤s ∧ s≤n+n/18)
    (j : 2*n/3-8≤t ∧ t≤2*n/3+8) (k : n/3-9≤u ∧ u≤n/3+9)
    (l : d=s-2*x-1) :
    (t≤x ∧ x≤t+2 → n/2+20<x ∧ x<3*n/4-20 ∧
      0≤x+d ∧ x+d<n/2-20 ∧ -n/2<d ∧ d< -n/4) ∧
    (u-3≤x ∧ x≤u-1 → n/4+20<x ∧ x<n/2-20 ∧
      n/2+20<x+d ∧ x+d<n ∧ n/4<d ∧ d<n/2) := by
  constructor <;> intro hw <;> grind

theorem nearPositive (n y d : R)
    (h : 694≤n) (a : 48≤d ∧ d≤n/12)
    (b : n/2+10≤y ∧ y≤n/2+11) :
    n/3+12<y-d ∧ y-d<n/2-20 ∧ 2*y-d+1≤n-25 := by grind

theorem nearNegative (n y d : R)
    (h : 694≤n) (a : 48≤-d ∧ -d≤n/12)
    (b : n/2-12≤y ∧ y≤n/2-11) :
    n/2+20<y-d ∧ y-d<2*n/3-12 ∧ n+25≤2*y-d+1 := by grind

theorem distance (n : R) (p : 694≤n) :
    1<n/12-(3*5+4*9) ∧ 1<n/12-(3*5+9+3*5+2*5) := by grind

theorem smallMoment (a b : Int) (h : 1≤a) (j : 0≤b)
    (p : a+b≤1) : a=1 ∧ b=0 := by omega

theorem weightFilter (q m w : Int) (a : 12*(q+60*m)≤35*w)
    (b : 0≤m) (c : w≤46) : q≤134 := by omega

-- The gain in the literal search is measured in units of 1/(2Z).
-- Here q = 4Q and w = 48 times the rounding allowance.
theorem forceBit (z q w m gain : R) (price : 0<z)
    (high : z*(35*w-12*q-720*m)<840*(2*z*gain)) :
    w/48-q/140-3*m/7<gain := by
  apply Classical.byContradiction
  intro h
  have := OrderedRing.mul_le_mul_of_nonneg_left
    (show gain≤w/48-q/140-3*m/7 by grind) (show 0≤z by grind)
  grind

theorem impossibleChoice (x y t d gain : R) (ok : t≤x) (improve : x+gain≤y)
    (cap : y≤t+d) (strict : d<gain) : False := by grind

theorem crossingParity (s d x y : Int) (h : s=x+y+1) (a : d=y-x) :
    (s-d)%2=1 ∧ x=(s-1-d)/2 ∧ y=x+d := by omega

theorem fixedSum (s x y l r v : Int) (h : s=x+y+1) :
    ((l≤y ∧ y<r) ↔ (s-r≤x ∧ x<s-l)) ∧
    (y-x<v ↔ (s-v+1)/2≤x) := by omega

theorem fixedDifference (s d x y t : Int) (p : s=x+y+1) (q : d=y-x) :
    (s≤t ↔ x<(t-d+1)/2) := by omega

-- Arithmetic of catalogue/progression.py. The final argument of
-- 'newton' is u choose 2, with u the distance from the starting index.
def newton (a b c u v : Int) := a+b*u+c*v

theorem triangular (u : Int) : 2*(u*(u-1)/2)=u*(u-1) := by
  let k := u/2
  have q : u=2*k ∨ u=2*k+1 := by unfold k; omega
  rcases q with q|q
  · have h : u*(u-1) = 2*(k*(u-1)) := by grind
    omega
  · have h : u*(u-1) = 2*(u*k) := by grind
    omega

theorem product (a b d e u v : Int) (h : 2*v=u*(u-1)) :
    (a+b*u)*(d+e*u)=newton (a*d) (a*e+b*d+b*e) (2*b*e) u v := by
  have p : b*e*(2*v)=b*e*(u*(u-1)) := by rw [h]
  unfold newton
  grind

theorem quotient (a b c d r u v : Int)
    (lo : 0≤r) (hi : r<d) :
    newton (d*a+r) (d*b) (d*c) u v / d = newton a b c u v ∧
    newton (d*a+r) (d*b) (d*c) u v % d = r := by
  have eq : newton (d*a+r) (d*b) (d*c) u v = r+d*newton a b c u v := by
    unfold newton
    grind
  rw [eq, Int.add_mul_ediv_left _ _ (show d≠0 by omega), Int.add_mul_emod_self_left,
      Int.ediv_eq_zero_of_lt lo hi, Int.emod_eq_of_lt lo hi]
  simp

theorem ray (a b u : Int) (start : 0<a) (step : 0≤b) (p : 0≤u) :
    0<a+b*u := by
  have := Int.mul_nonneg step p
  omega

theorem intercept (a b k : Int) :
    a+b*(k-57)=b*k+(a-57*b) := by grind

-- If either army grows at a nonzero rate relative to the target,
-- the intercept of the other would violate a charged upper bound.
theorem census (u w b k j f : Int) (h : 57≤k) (a : -7≤j) (d : j≤7)
    (g : f=3*(w+b)-j*u) (x : f+w-j≤53) (y : f+b+j≤53) :
    (0≤u*k+w ∧ 0≤-u*k+b ↔ u=0 ∧ 0≤w ∧ 0≤b) := by
  by_cases z : u=0
  · simp [z]
  by_cases t : 1≤u
  · have := Int.mul_nonneg (show 0≤u-1 by omega) (show 0≤k-j by omega)
    grind
  · have := Int.mul_nonneg (show 0≤ -u-1 by omega) (show 0≤k+j by omega)
    grind

theorem charge (u w b j : Int) (h : u=0) (a : 0≤w) (c : 0≤b) :
    0≤3*(w+b)-j*u := by grind

theorem bound (a b x y t : Int) (p : x≤a) (q : y≤b) (h : 0≤t+x+y) :
    0≤t+a+b ∧ -t-b≤x ∧ -t-a≤y := by omega

theorem branch (g v : Int) :
    (0≤g-max v 0 ↔ v≤g ∧ 0≤g) ∧
    (0≤g-max (-v) 0 ↔ -v≤g ∧ 0≤g) := by omega

theorem trim (t a b : Nat) :
    8*(a+2*b*(t+1))=8*a+16*b*(t+1) := by grind

-- The finite census gives the numbers (balanced, white surplus) in
-- residues 0, 2, ..., 10. Each orientation is distinct.
def totals (t : Nat) (r : Nat × Nat) :=
  (8*(r.1+2*r.2*(t+1)), min r.2 1)

theorem placements (t : Nat) :
    [(4,0),(80,8),(32,0),(20,0),(34,1),(94,4)].map (totals t) =
    [(32,0),(640+128*(t+1),1),(256,0),(160,0),(272+16*(t+1),1),
     (752+64*(t+1),1)] := by
  simp [totals] <;> omega

theorem boundary (n e : Nat) (s : 694≤n) (v : n%2=0)
    (a : e≤7) (b : e=7 → n%12=10) :
    (100*e>n ↔ n=694 ∧ e=7) ∧ (n=694 ∨ 696≤n) ∧ 57≤n/12 := by omega

theorem shortfall (t : Nat) :
    (totals t (92,4)).1+16 = (totals t (94,4)).1 := by
  unfold totals
  simp
  omega

end Local
