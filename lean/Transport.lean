/- Twelve triangles, pencil moments, side strips and the entry threshold. -/
namespace Transport

theorem flip (i j h l : Int) :
    11-i+(11-j)+(1-h)=23-(i+j+h) ∧
    36+(11-i)-(11-j)-(1-l)=71-(36+i-j-l) := by omega

theorem steps (p m i k j u v : Int)
    (z : 6*i+j-p*k=m) :
    6*(i+p*u+(p+1)*v)+j-p*(k+6*(u+v))=m+6*v ∧
    (p+1)*(k+6*(u+v))-6*(i+p*u+(p+1)*v)-j=k-m+6*u := by grind

theorem seed (u v k w : Int)
    (l : 0<u) (r : 0<v) (s : u+v=13*k) (pos : 0<w)
    (hu : u%(13*w)≠0) (hv : v%(13*w)≠0) :
    ∃ b c i j t : Int, 0<b ∧ 0<c ∧ b<13*w ∧ c<13*w ∧
      0≤i ∧ 0≤j ∧ 0<t ∧ t<2*w ∧ u=b+13*w*i ∧ v=c+13*w*j ∧ k=t+w*(i+j) := by
  let i := u/(13*w)
  let j := v/(13*w)
  have P : 0 < 13*w := by omega
  have hi : 0≤i := Int.ediv_nonneg (by omega) (by omega)
  have hj : 0≤j := Int.ediv_nonneg (by omega) (by omega)
  have iu : u=u%(13*w)+13*w*i := (Int.emod_add_mul_ediv u _).symm
  have jv : v=v%(13*w)+13*w*j := (Int.emod_add_mul_ediv v _).symm
  have c := Int.emod_nonneg u (show 13*w≠0 by omega)
  have d := Int.emod_nonneg v (show 13*w≠0 by omega)
  have e := Int.emod_lt_of_pos u P
  have f := Int.emod_lt_of_pos v P
  have g : 13*(k-w*(i+j))=u%(13*w)+v%(13*w) := by grind
  exact ⟨u%(13*w),v%(13*w),i,j,k-w*(i+j),by omega⟩

theorem translation (S k w l r L H i j : Int) :
    (w+S*j)*L+(k+S*i)*H-r*l=(w*L+k*H-r*l)+S*(j*L+i*H) := by grind

theorem cone (a b c i j m f : Int) (ib : 0≤b) (ip : 0≤i)
    (sm : m≤i+j)
    (peak : a-c*j-b*max 0 (m-j)≤f) : a-b*i-c*j≤f := by
  have le : max 0 (m-j)≤i := by omega
  have le2 := Int.mul_le_mul_of_nonneg_left le ib
  omega

open Std Lean.Grind
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]

theorem sq (x : R) : 0≤x*x := by
  by_cases h : 0≤x
  · exact OrderedRing.mul_nonneg h h
  · exact OrderedRing.mul_nonneg_of_nonpos_of_nonpos (by grind) (by grind)

theorem transfer (c s t f : R) (cap : -c≤f ∧ f≤c)
    (a : s=1 ∨ s= -1) (b : t=1 ∨ t= -1) : c*s*t≤c+f*(t-s) := by
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> grind

theorem charge (g b d e r c z : R) (rb : 10*r≤1) (cb : 10*c≤1)
    (b0 : 0≤b) (d0 : 0≤d) (z0 : 0≤z) (field : e+(b+d)/10≤g) :
    e*z≤(g-r*b-c*d)*z := by
  have := OrderedRing.mul_le_mul_of_nonneg_right rb b0
  have := OrderedRing.mul_le_mul_of_nonneg_right cb d0
  apply OrderedRing.mul_le_mul_of_nonneg_right _ z0
  grind

theorem absorb (r c a b x : R) (rb : 10*r≤1) (cb : 10*c≤1)
    (lo : r/8≤a) (hi : c/8≤b)
    (cap : x+a+b≤10*((a-r/8)*c+(b-c/8)*r)) : x+(r+c)/8≤0 := by
  have := OrderedRing.mul_le_mul_of_nonneg_left cb (show 0≤a-r/8 by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_left rb (show 0≤b-c/8 by grind)
  grind

theorem grid (r c k : R) (r0 : 0≤r) (c0 : 0≤c) (l : r≤1/10)
    (h : c≤1/10) :
    113+(15*r+3*c)*k/4-(r+c)*k*k/40≤128 := by
  have := OrderedRing.mul_nonneg r0 (sq (k-75))
  have := OrderedRing.mul_nonneg c0 (sq (k-15))
  grind

theorem longGrid (r c k : R) (r0 : 0≤r) (c0 : 0≤c) (lo : 416≤k) :
    64+(15*r+3*c)*k/4-(r+c)*k*k/40≤64 := by
  have k0 : 0≤k := by grind
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg r0 k0) (show 0≤k-150 by grind)
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg c0 k0) (show 0≤k-30 by grind)
  grind

theorem combine (x a e : R) (x0 : 0≤x) (e0 : 0≤e)
    (cap : 12*x≤a+12*e) (hi : a≤4) (low : e≤1/5) :
    x*x/9≤a*a/1296+(13/135)*e := by
  have := OrderedRing.mul_nonneg (show 0≤a+12*e-12*x by grind)
    (show 0≤a+12*e+12*x by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_left hi e0
  have := OrderedRing.mul_le_mul_of_nonneg_left low e0
  grind

theorem continuous (x a e : R) (x0 : 0≤x) (e0 : 0≤e)
    (cap : 12*x≤a+12*e) (hi : a≤4) (low : e≤1/5) :
    9*x*x/64≤a*a/1024+e/8 := by
  have := OrderedRing.mul_nonneg (show 0≤a+12*e-12*x by grind)
    (show 0≤a+12*e+12*x by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_left hi e0
  have := OrderedRing.mul_le_mul_of_nonneg_left low e0
  grind

theorem paid (q a y e b d u v z : R)
    (mom1 : a*a≤16*u) (mom2 : y*y≤24*v)
    (gridCost : d+e/10≤b+e/8)
    (integral : u/81+v/768+e/8≤q+z+d) :
    a*a/1296+y*y/18432+e/10≤q+z+b := by grind

theorem cross (m u v : R)
    (plus : u+v≤m) (neg : -u-v≤m) :
    u*v≤m*m/4 := by
  have := sq (u-v)
  have := OrderedRing.mul_nonneg (show 0≤m-u-v by grind) (show 0≤m+u+v by grind)
  grind

theorem stability (q a y e x b m : R) (small : 540*m≤1)
    (e0 : 0≤e) (axis : x*x/9≤a*a/1296+(13/135)*e)
    (paid : a*a/1296+y*y/18432+e/10≤q+m*m/4+m*y+2*m*e+b) :
    x*x/9+(y-9216*m)*(y-9216*m)/18432≤q+b+18433*m*m/4 := by
  have := OrderedRing.mul_le_mul_of_nonneg_left small e0
  grind

theorem near (q x y m b : R)
    (bound : x*x/9+(y-9216*m)*(y-9216*m)/18432≤q+b+18433*m*m/4) :
    x*x≤9*(q+b+4609*m*m) ∧ y*y≤36864*(q+b+9217*m*m) := by
  have := sq (y-9216*m)
  have := sq (y-18432*m)
  have := sq m
  have := sq x
  grind

theorem entry (q m : R) (lo : 0≤q) (h : q+7*m/2≤1/12500) :
    1120*(q+7*m/2)<1/7 ∧ 1232*(q+7*m/2)+m<1/10 ∧ 540*m≤1 := by grind

theorem segment (z t w : R) (moment : z*z≤2*t) :
    w*z-t/768≤384*w*w ∧ w*z-t/1536≤768*w*w := by
  have := sq (z-768*w)
  have := sq (z-1536*w)
  grind

theorem mix (m u v a b : R) (pos : 0≤u) (pos' : 0≤v)
    (eq : u+v=m) :
    (u*a+v*b)*(u*a+v*b)≤m*(u*a*a+v*b*b) := by
  subst m
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg pos pos') (sq (a-b))
  grind

theorem improved (q x y m e b w u v : R) (pos : 0≤u) (pos' : 0≤v)
    (eq : u+v=m) (sm : 540*m≤1) (z : 0≤e)
    (h : x*x/9+w+e/270≤q+b+u*v+2*m*e)
    (signed : -w≤m*(857*u+936*v))
    (signed' : y*y/36864-w≤2*m*(857*u+936*v)) :
    x*x≤9*(q+b+936*m*m) ∧ x*x/9+y*y/36864≤q+b+1872*m*m := by
  subst m
  have := OrderedRing.mul_le_mul_of_nonneg_left sm z
  have := sq u
  have := OrderedRing.mul_nonneg pos pos'
  grind

theorem boundary (q x m e b w u v : R) (pos : 0≤u) (pos' : 0≤v)
    (eq : u+v=m) (sm : 768*m≤1) (z : 0≤e)
    (h : x*x/9+w+e/270≤q+b+u*v+2*m*e)
    (signed : -w≤m*(704*u+831*v)) : x*x≤9*(q+b+831*m*m) := by
  have := OrderedRing.mul_le_mul_of_nonneg_left (show 540*m≤1 by grind) z
  have := sq u
  have := OrderedRing.mul_nonneg pos pos'
  subst m
  grind

-- The symmetric borders of the comparison square.

def row (k x : Int) : Prop := x < 3*k ∨ 6*k ≤ x ∧ x < 9*k
def col (k y : Int) : Prop := y < 6*k
def dif (k z : Int) : Prop := (-4)*k ≤ z ∧ z < 0 ∨ 4*k ≤ z
def same (k x y : Int) : Prop := (row k x ↔ col k y) ∧
    (col k y ↔ x+y < 12*k) ∧ (col k y ↔ dif k (x-y))

theorem insideTop (k d x y : Int) (a : 2*d ≤ k)
    (b : 0 ≤ x) (c : x < d) (e : 0 ≤ y) (f : y < 12*k) :
    same k x y ↔ x+1 ≤ y ∧ y ≤ x+4*k := by
  unfold same row col dif
  omega

theorem insideBottom (k d x y : Int) (a : 2*d ≤ k)
    (b : 12*k-d ≤ x) (c : x < 12*k) (_e : 0 ≤ y) (f : y < 12*k) :
    same k x y ↔ x-4*k+1 ≤ y ∧ y ≤ x := by
  unfold same row col dif
  omega

theorem insideLeft (k d x y : Int) (a : 2*d ≤ k)
    (b : 0 ≤ y) (c : y < d) (e : d ≤ x) (f : x < 12*k-d) :
    same k x y ↔ 6*k ≤ x ∧ x < 9*k := by
  unfold same row col dif
  omega

theorem insideRight (k d x y : Int) (a : 2*d ≤ k)
    (b : 12*k-d ≤ y) (c : y < 12*k) (e : d ≤ x) (f : x < 12*k-d) :
    same k x y ↔ 3*k ≤ x ∧ x < 6*k := by
  unfold same row col dif
  omega

theorem insideBands (k d x y : Int) (a : 2*d ≤ k) :
    ((0 ≤ x ∧ x < d ∧ x < y ∧ y ≤ x+4*k) →
       (0 ≤ x+y ∧ x+y < 6*k ∧ -4*k ≤ x-y ∧ x-y < 0)) ∧
    ((12*k-d ≤ x ∧ x < 12*k ∧ x-4*k < y ∧ y ≤ x) →
       (18*k ≤ x+y ∧ x+y < 24*k ∧ 0 ≤ x-y ∧ x-y < 4*k)) ∧
    ((0 ≤ y ∧ y < d ∧ 6*k ≤ x ∧ x < 9*k) →
       (6*k ≤ x+y ∧ x+y < 10*k ∧ 4*k ≤ x-y ∧ x-y < 9*k)) ∧
    ((12*k-d ≤ y ∧ y < 12*k ∧ 3*k ≤ x ∧ x < 6*k) →
       (14*k ≤ x+y ∧ x+y < 18*k ∧ -9*k ≤ x-y ∧ x-y < -4*k)) := by omega

theorem outsideTop (k d i y : Int) (a : 2*d ≤ k)
    (b : 1 ≤ i) (c : i ≤ d) (e : 0 ≤ y) (f : y < 12*k) :
    (same k (-i) y ↔ y ≤ 4*k-i) ∧
    ((col k y ∧ ¬same k (-i) y) → (-7)*k ≤ -i-y ∧ -i-y < (-4)*k) ∧
    (¬ col k y → 3*k-d ≤ -i+y+1 ∧ -i+y < 12*k) := by
  unfold same row col dif
  omega

theorem outsideBottom (k d i y : Int) (a : 2*d ≤ k)
    (b : 1 ≤ i) (c : i ≤ d) (e : 0 ≤ y) (f : y < 12*k) :
    (same k (12*k-1+i) y ↔ 8*k+i ≤ y) ∧
    ((¬ col k y ∧ ¬same k (12*k-1+i) y) →
        4*k ≤ 12*k-1+i-y ∧ 12*k-1+i-y < 7*k) ∧
    (col k y → 12*k ≤ 12*k-1+i+y ∧ 12*k-1+i+y+1 ≤ 21*k+d) := by
  unfold same row col dif
  omega

theorem outsideLeft (k d i x : Int) (a : 2*d ≤ k)
    (b : 1 ≤ i) (c : i ≤ d) (e : 0 ≤ x) (f : x < 12*k) :
    (same k x (-i) ↔ 6*k ≤ x ∧ x < 9*k) ∧
    ((row k x ∧ ¬same k x (-i)) → 0 < x+i ∧ x+i < 4*k) ∧
    (¬ row k x → 3*k-d ≤ x-i+1 ∧ x-i < 12*k) := by
  unfold same row col dif
  omega

theorem outsideRight (k d i x : Int) (a : 2*d ≤ k)
    (b : 1 ≤ i) (c : i ≤ d) (e : 0 ≤ x) (f : x < 12*k) :
    (same k x (12*k-1+i) ↔ 3*k ≤ x ∧ x < 6*k) ∧
    ((¬ row k x ∧ ¬same k x (12*k-1+i)) →
       (-4)*k < x-(12*k-1+i) ∧ x-(12*k-1+i) < 0) ∧
    (row k x → 12*k ≤ x+(12*k-1+i) ∧ x+(12*k-1+i)+1 ≤ 21*k+d) := by
  unfold same row col dif
  omega

-- The middle difference band on an added row is paid for by
-- the discarded corner sums in the entry comparison of Section 5.
theorem middlePaid (k d x y : Int) (a : 10*d≤k) (g : 1≤d)
    (b : 135*(x-y)≤144*k+270) (c : 135*(y-x)≤144*k+270) :
    (x<d → x+y+1≤3*k) ∧ (12*k-d≤x → 21*k≤x+y+1) := by omega

theorem outerCorners (k d i j : Int) (a : 2*d ≤ k)
    (b : 1 ≤ i) (c : i ≤ d) (e : 1 ≤ j) (f : j ≤ d) :
    (same k (-i) (-j) ↔ j < i) ∧
    (same k (12*k-1+i) (12*k-1+j) ↔ j ≤ i) ∧
    ¬same k (-i) (12*k-1+j) ∧ ¬same k (12*k-1+i) (-j) := by
  unfold same row col dif
  omega

theorem outerTotal (k d : Int) :
    2*(14*k*d-d*d)+d*(d-1)+d*(d+1) = 2*(14*k*d) := by grind

theorem boundaryRate (k d i : Int) (a : 2*d ≤ k)
    (b : 1 ≤ i) (c : i ≤ d) :
    3*k ≤ 4*k+1-i ∧ 3*k ≤ 4*k-i ∧
    (4*k+1-i)+(4*k-i)+3*k+3*k=14*k-(2*i-1) := by omega

theorem sumOdd (d : Nat) :
    (List.range d).foldl (fun a i => a+(2*i+1)) 0 = d*d := by
  induction d with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp
    grind

theorem scale (x y b : R) (h : x ≤ y) (i : 0 ≤ b) : x*b ≤ y*b := by
  have := OrderedRing.mul_nonneg (show 0 ≤ y-x by grind) i
  grind

theorem root (x y : R) (hy : 0 ≤ y) (sq : x*x ≤ y*y) : x ≤ y := by
  apply Classical.byContradiction
  intro h
  have := OrderedRing.mul_pos (show 0 < x-y by grind) (show 0 < x+y by grind)
  grind

theorem squares (x y : R) (a : 0 ≤ x) (b : x ≤ y) : x*x ≤ y*y := by
  have := OrderedRing.mul_nonneg (show 0 ≤ y-x by grind) (show 0 ≤ x+y by grind)
  grind

theorem floorGuard (k d T : R) (a : 1 ≤ d)
    (b : 7*(12*k+2*d)*(12*k+2*d) ≤ 48*T+28) :
    42*k*k+14*d*k ≤ 2*T := by
  have := squares 1 d (by grind) a
  grind

theorem floorGuardBelow (k d T : R) (a : 1 ≤ d)
    (b : 7*(12*k-2*d)*(12*k-2*d) ≤ 48*T+28) :
    42*k*k-14*d*k ≤ 2*T := by
  have := squares 1 d (by grind) a
  grind

theorem thinCap (k d T : R) (a : 0 ≤ d) (g : 2*d ≤ k)
    (b : 48*T ≤ 7*(12*k+2*d)*(12*k+2*d)) :
    T ≤ 6*k*(7*k/2+2*d) := by
  have := scale (2*d) k d g a
  have := sq d
  grind

theorem cropCost (k d j v T B loss : R)
    (a : 0 ≤ k) (b : 0 ≤ d) (c : v ≤ j+2*d)
    (h : 42*k*k+14*d*k ≤ 2*T)
    (u : B ≤ 24*k*d+2*d*v+4*d*d+(7*k/2+2*d)*v)
    (r : loss ≤ 42*k*k-2*T+B) :
    loss ≤ (17*d+7*j/2)*k+12*d*d+4*d*j := by
  have := scale v (j+2*d) k c a
  have := scale v (j+2*d) d c b
  grind

theorem cropEstimate (k d j loss : R)
    (a : 0 ≤ d) (b : 0 ≤ j) (c : 210000*d+43500*j ≤ k)
    (r : loss ≤ (17*d+7*j/2)*k+12*d*d+4*d*j) :
    loss ≤ 81*k*k/1000000 := by
  have := scale (12*d+4*j) (k/1000) d (by grind) a
  have := scale (17001*d/1000+7*j/2) (81*k/1000000) k (by grind) (by grind)
  grind

theorem padEstimate (k d j loss : R)
    (a : 0 ≤ d) (b : 0 ≤ j) (c : 173000*d+43500*j ≤ k)
    (r : loss ≤ (14*d+7*j/2)*k) :
    loss ≤ 81*k*k/1000000 := by
  have := scale (14*d+7*j/2) (81*k/1000000) k (by grind) (by grind)
  grind

theorem orientation (k d j q e : R)
    (a : 0 ≤ d) (b : 0 ≤ j) (c : 173000*d+43500*j ≤ k)
    (g : q ≤ 81/1000000) (h : e*k ≤ 1232*q*k+j+2*d) (i : 0 < k) :
    1120*q < 1/7 ∧ e ≤ 1/10 := by
  have := scale q (81/1000000) k g (by grind)
  by_cases p : e ≤ 1/10
  · grind
  have := OrderedRing.mul_pos (show 0 < e-1/10 by grind) i
  grind

theorem addition (k d t z T K B : R)
    (f : 42*k*k+14*d*k ≤ 2*T) (g : 2*T ≤ K+B)
    (h : B ≤ 14*d*k-d*d+d*z+t*(z-3*k)+4*d*d) :
    42*k*k-K+3*k*t ≤ (d+t)*z+3*d*d := by grind

theorem removal (k d z T K B : R)
    (f : 42*k*k-14*d*k ≤ 2*T) (g : 2*T+B ≤ K)
    (h : 14*d*k-d*z ≤ B) :
    42*k*k-K ≤ d*z+3*d*d := by
  have := sq d
  grind

theorem compatible (k d j t c v : R)
    (h : 27100*d+8700*j ≤ k) (i : 0 ≤ d) (g : 0 ≤ j)
    (a : t ≤ 4*d) (b : c = d+t) (l : v ≤ j+t) :
    768*(c+v) ≤ k := by grind

theorem singleHalf (w y M : R) (h : y*y ≤ 2*M) :
    w*y-M/768 ≤ 384*w*w := by
  have := sq (y-768*w)
  grind

theorem borderMix (u v p s : R) (a : 0 ≤ u) (b : 0 ≤ v) :
    (u*p+v*s)*(u*p+v*s) ≤ (u+v)*(u*p*p+v*s*s) := by
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg a b) (sq (p-s))
  grind

theorem signedCap (z c v : R) (h : 0 ≤ v) (g : 0 ≤ c)
    (a : z*z ≤ 831*v*v) : (68*c+z)*(68*c+z)+v*v/4 ≤ (68*c+29*v)*(68*c+29*v) := by
  have := sq v
  have := root z (29*v) (by grind) (by grind)
  have := scale z (29*v) c (by grind) g
  grind

theorem differenceCap (k d t j : R) (i : 0 ≤ d) (g : 0 ≤ j)
    (a : 0 ≤ t) (b : t ≤ 4*d) (s : 27100*d+8700*j ≤ k) :
    12*t*(270*d+87*j)+(68*(d+t)+29*(j+t))*(68*(d+t)+29*(j+t))
        ≤ (68*d+29*j)*(68*d+29*j)+3*k*t := by
  have := scale (27100*d+8700*j) k t s a
  have := scale t (4*d) t b a
  have := OrderedRing.mul_nonneg i a
  have := OrderedRing.mul_nonneg g a
  grind

theorem base (d j : R) (a : 1 ≤ d) (b : 0 ≤ j) :
    64+3*d*d+12*d*(270*d+87*j)+(68*d+29*j)*(68*d+29*j)
        < (270*d+87*j)*(270*d+87*j)/9 := by
  have := squares 1 d (by grind) a
  have := OrderedRing.mul_nonneg (show 0 ≤ d by grind) b
  grind

theorem cap (k d t j x : R) (i : 1 ≤ d) (g : 0 ≤ j)
    (a : 0 ≤ t) (b : t ≤ 4*d) (s : 27100*d+8700*j ≤ k)
    (h : x*x/9+3*k*t ≤ 64+3*d*d+12*(d+t)*x+
          (68*(d+t)+29*(j+t))*(68*(d+t)+29*(j+t))) :
    x < 270*d+87*j := by
  apply Classical.byContradiction
  intro hn
  have := differenceCap k d t j (by grind) g a b s
  have := base d j i g
  have := OrderedRing.mul_nonneg (show 0 ≤ x-(270*d+87*j) by grind)
    (show 0 ≤ x+(270*d+87*j)-108*(d+t) by grind)
  grind

theorem close (k d j n x e : R)
    (i : 0 ≤ d) (a : 12*k-2*d ≤ n) (s : 27100*d+8700*j ≤ k)
    (g : x < 270*d+87*j) (b : e ≤ 12*x+5*d) : 100*e < n := by grind

theorem noBorder (k j x : R) (s : 519000+43500*j ≤ k) (a : 0≤j)
    (h : x*x/9 ≤ 64+(29*j)*(29*j)) :
    x≤24+87*j ∧ 100*(12*x)≤12*k := by
  have := root x (24+87*j) (by grind) (by grind)
  grind

theorem uniform (k d j n : Nat) (a : 6228000+522000*j ≤ n)
    (b : (n+2*d=12*k ∧ d ≤ 3) ∨ (n=12*k+2*d ∧ d ≤ 2)) :
    173000*d+43500*j ≤ k ∧ (n=12*k+2*d → 210000*d+43500*j ≤ k) := by omega

end Transport
