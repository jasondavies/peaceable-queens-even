/- Arithmetic and interpolation for the half-row bound, including the balanced case. -/
namespace HalfRows

def total (n : Int) := (7*n*n+12)/24

def army (n : Int) := 7*n*n/48

def small (n : Int) :=
  n ≤ 14 ∨ n = 16 ∨ n = 18 ∨ n = 20 ∨ n = 28 ∨
    n = 30 ∨ n = 32 ∨ n = 40 ∨ n = 42 ∨ n = 54

def extra (n j : Int) :=
  (j = 1 ∧ (n = 44 ∨ n = 52 ∨ n = 56 ∨ n = 64)) ∨
  (j = 2 ∧ (n = 66 ∨ n = 78 ∨ n = 90 ∨ n = 102))

theorem split (n : Int) (_pos : 0 < n) (even : n % 2 = 0) :
    ∃ k d a : Int, n = 12*k-2*d ∧ -2 ≤ d ∧ d ≤ 3 ∧
      (a = d ∨ a = -d) ∧ 0 ≤ a ∧ (small n ∨ (0 < k ∧ 2*a ≤ k)) := by
  let k := (n+6)/12
  let d := 6*k-n/2
  refine ⟨k, d, if d < 0 then -d else d, ?_⟩
  dsimp [k, d, small]
  split <;> omega

theorem rays (n k d a j : Int) (h : n = 12*k-2*d) (lo : -2 ≤ d) (hi : d ≤ 3)
    (e : a = d ∨ a = -d) (step : 2*a ≤ k) (un : 0 < j) (short : j < a) :
    extra n j ∨ (d = 3 ∧ j = 1 ∧ 6 ≤ k) ∨
     (2*(a+j) ≤ k ∧ ((a = 2 ∧ j = 1) ∨ (d = 3 ∧ j = 2))) := by
  dsimp [extra]
  by_cases r : k < 2*(a+j)
  · have hk : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · omega

theorem constant (d : Int) (lo : -2 ≤ d) (hi : d ≤ 3) :
    2*(7*(d*d)/12)+(if d = 0 then 0 else 1) =
      d*d+(if d = 3 then 2 else if d = 2 ∨ d = -2 then 1 else 0) := by
  have h : d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem target (k d : Int) (lo : -2 ≤ d) (hi : d ≤ 3) :
    total (12*k-2*d) = 42*k*k-14*d*k+2*(7*(d*d)/12)+(if d = 0 then 0 else 1) := by
  have sq : 7*(12*k-2*d)*(12*k-2*d) = 24*(42*k*k-14*d*k)+28*(d*d) := by grind
  have h : d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  unfold total
  rw [sq]
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem discard (n w b : Int) (score : 2*min w b ≤ total n) (pos : 0 < n)
    (even : n % 2 = 0) : min w b ≤ army n := by
  obtain ⟨k,d,a,rfl,lo,hi,_⟩ := split n pos even
  rw [target k d lo hi] at score
  unfold army
  have sq : 7*(12*k-2*d)*(12*k-2*d) = 48*(21*k*k-7*d*k)+4*(7*(d*d)) := by grind
  have st : 42*k*k-14*d*k = 2*(21*k*k-7*d*k) := by grind
  rw [sq]
  omega

theorem splitPins (a b c : Int) (la : 0 ≤ a) (ha : a ≤ 1)
    (lb : 0 ≤ b) (hb : b ≤ 1) (lc : 0 ≤ c) (hc : c ≤ 1) :
    (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
    (a = 1 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 1 ∧ c = 1) := by omega

theorem intSquare (x y : Int) (h : 0 ≤ x) (l : x ≤ y) : x*x ≤ y*y := by
  have := Int.mul_nonneg (show 0 ≤ y-x by omega) (show 0 ≤ y+x by omega)
  grind

theorem far (k j h : Int) (step : 0 < k) (pos : 0 ≤ h) (le : 2*h ≤ 13*k)
    (big : 9*k ≤ 2*j) :
    144*(2*(h*h-j*j)) ≤ 144*total (2*h)-j*j := by
  have a : 4*(h*h) ≤ 169*(k*k) := by
    have := intSquare (2*h) (13*k) (by omega) le
    grind
  have b : 81*(k*k) ≤ 4*(j*j) := by
    have := intSquare (9*k) (2*j) (by omega) big
    grind
  have c : 1 ≤ k*k := by have := intSquare 1 k (by decide) step; omega
  unfold total
  have s : 7*(2*h)*(2*h) = 28*(h*h) := by grind
  rw [s]
  omega

def sides (d : Int) := d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3

theorem square (k d : Int) :
    7*(12*k-2*d)*(12*k-2*d) = 48*(21*k*k-7*d*k) + 28*d*d := by grind

theorem formulas (k d : Int) (hd : sides d) :
    army (12*k-2*d) = 21*k*k-7*d*k+7*(d*d)/12 ∧
    total (12*k-2*d) = 2*army (12*k-2*d) + (if d = 0 then 0 else 1) := by
  have h := square k d
  unfold total army
  unfold sides at hd
  have p : 21*k*k-7*d*k+7*(d*d)/12 = (48*(21*k*k-7*d*k) + 28*d*d)/48 := by
    have q : 28*d*d = 4*(7*(d*d)) := by grind
    omega
  rw [h]
  refine ⟨p.symm, ?_⟩
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem threshold (k d : Int) (hd : sides d) (hne : d ≠ 0) :
    total (12*k-2*d)+1 = 42*k*k-14*d*k+2*(7*(d*d)/12+1) := by
  have ⟨hu,hv⟩ := formulas k d hd
  rw [hv, hu, ite_eq_right hne]
  grind

theorem integral (n w b : Int) (h : w+b < total n+1) : w+b ≤ total n := by omega

theorem trim (n k d i x : Int) (hs : n = 12*k-2*d)
    (p : d ≤ i*k+x) (q : i*k+x < 12*k-d) :
    0 ≤ i*k+x-d ∧ i*k+x-d < n := by omega

theorem extend (n k a i x : Int) (hs : n = 12*k+2*a)
    (p : k-a ≤ i*k+x) (q : i*k+x < 13*k+a) :
    0 ≤ i*k+x-(k-a) ∧ i*k+x-(k-a) < n := by omega

theorem readings (k i j x y n h l : Int) :
    (i+j+h)*k+(x+y-h*k)=i*k+x+(j*k+y) ∧
    (n+i-j-l-n)*k+(x-y+l*k)=i*k+x-(j*k+y) := by
  constructor <;> grind

theorem jitter (k x y h l c u : Int)
    (sp : 0 ≤ x+y+c-h*k) (sq : x+y+c-h*k < k)
    (dp : 0 ≤ x-y-u+l*k) (dq : x-y-u+l*k < k) :
    (x+y+c)%k-c=x+y-h*k ∧ (x-y-u)%k+u=x-y+l*k := by
  have a := Int.emod_eq_of_lt sp sq
  have b := Int.emod_eq_of_lt dp dq
  rw [Int.sub_mul_emod_self_right] at a
  rw [Int.add_mul_emod_self_right] at b
  omega

theorem swapSum (x y k h : Int) : x+y-h*k = y+x-h*k := by omega

theorem swapDifference (x y k l : Int) :
    x-y+l*k=(k-1-y)-(k-1-x)+l*k := by omega

theorem swapGap (a b : Int) : (1-b)-(1-a)=a-b := by omega

open Std Lean.Grind
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]

theorem price (p c h j : R) (a : c = h-j) (b : 2*h*(1-p)=c) :
    h*(2*p-1)=j ∧ 2*h*p=h+j := by grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem symmetry (p w b : R) :
    p*w+(1-p)*b = (1-p)*b+(1-(1-p))*w := by grind

theorem scale (w b p q t : R) (h : 6*q*(2*p-1)=t) :
    (q+t/6)*w + (q-t/6)*b = q*(2*(p*w+(1-p)*b)) := by grind

theorem area (w b h j : R) (a : 0 ≤ h-j) (c : 0 ≤ h+j)
    (l : w ≤ (h-j)*h) (r : b ≤ (h+j)*h) :
    (h+j)*w+(h-j)*b ≤ h*(2*(h*h-j*j)) := by
  have := OrderedRing.mul_le_mul_of_nonneg_left l c
  have := OrderedRing.mul_le_mul_of_nonneg_left r a
  grind

theorem weight (w b p m : R) (mw : m ≤ w) (mb : m ≤ b) (a : 0 ≤ p) (c : p ≤ 1) :
    m ≤ p*w+(1-p)*b := by
  have hu := OrderedRing.mul_le_mul_of_nonneg_left mw a
  have hv := OrderedRing.mul_le_mul_of_nonneg_left mb
    (show 0 ≤ 1-p by grind)
  grind

theorem anchor (l u g a b z : R) (p : 0 ≤ z) (lo : l ≤ g) (hi : g ≤ u)
    (v : 0 ≤ a) (t : 0 ≤ b) : 0 ≤ z*(a*(g-l)+b*(u-g)) := by
  have ha := OrderedRing.mul_le_mul_of_nonneg_left lo v
  have hb := OrderedRing.mul_le_mul_of_nonneg_left hi t
  exact OrderedRing.mul_nonneg p (by grind)

theorem interp (x y z f g h : R) (v : x+y+z=1) :
    x*(f-(x*f+y*g+z*h)) + y*(g-(x*f+y*g+z*h)) + z*(h-(x*f+y*g+z*h)) = 0 := by grind

theorem mean (x y z a b c f g h : R) (v : x+y+z=1) :
    x*a*(f-(x*f+y*g+z*h)) + y*b*(g-(x*f+y*g+z*h)) + z*c*(h-(x*f+y*g+z*h)) =
    x*y*(a-b)*(f-g)+x*z*(a-c)*(f-h)+y*z*(b-c)*(g-h) := by grind

theorem skew (x y z a b c d e f : R) (ab : a+b=0) (cd : c+d=0) (ef : e+f=0) :
    x*(y*a+z*c) + y*(x*b+z*e) + z*(x*d+y*f)=0 := by grind

theorem drift (q u a b g h : R)
    (v : (q-u)*a-g=(q-u)*b-h) :
    ((q-u)*a-g)+((u-q)*b+h)=0 := by grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem pair (x y z a b c d e f : R) :
    (x*a+y*b+z*c)*(x*d+y*e+z*f) =
    x*x*(a*d)+y*y*(b*e)+z*z*(c*f)+x*y*(a*e+b*d)+x*z*(a*f+c*d)+y*z*(b*f+c*e) := by
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem triple (x y z a b c d e f u v w : R) :
    (x*x*a+y*y*b+z*z*c+x*y*d+x*z*e+y*z*f)*(x*u+y*v+z*w) =
    x*x*x*(a*u)+y*y*y*(b*v)+z*z*z*(c*w)+x*x*y*(a*v+d*u)+x*x*z*(a*w+e*u)+
    y*y*x*(b*u+d*v)+y*y*z*(b*w+f*v)+z*z*x*(c*u+e*w)+z*z*y*(c*v+f*w)+
    x*y*z*(d*w+e*v+f*u) := by grind

theorem lift (x y z a b : R) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (m : a ≤ b) : x*y*z*a ≤ x*y*z*b :=
  OrderedRing.mul_le_mul_of_nonneg_left m
    (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hx hy) hz)

theorem finalScale (k a d j t p : R) (v : k*a=d) (u : k*t=j) :
    k*k*(42-14*a+p*a*a-t*t/144) = 42*k*k-14*d*k+p*d*d-j*j/144 := by grind

theorem cancel (q u b c : R) (pos : 0 < q) (h : q*u+c ≤ q*b+c) : u ≤ b := by
  by_cases e : u ≤ b
  · exact e
  · have := OrderedRing.mul_pos pos (show 0 < u-b by grind)
    grind

theorem loss (v m j : R) (priceBound : 2*v ≤ m-j*j/144) :
    2*v ≤ m ∧ (m ≤ 2*v → j = 0) := by
  have a : 0 ≤ j*j := by
    by_cases h : 0 ≤ j
    · exact OrderedRing.mul_nonneg h h
    · have k : 0 ≤ -j := by grind
      have := OrderedRing.mul_nonneg k k
      grind
  have b : 0 ≤ j*j/144 := by grind
  constructor
  · grind
  · intro p
    have e : j*j=0 := by grind
    grind

-- The stricter comparison at exactly half the columns.

theorem twoPointDrift (x y u v : R) :
    x+y=1 → u=v → (x*(0-y)*u+y*(1-y)*v)=0 := by grind

theorem average (t w b M : R)
    (a : (1+t)*w+(1-t)*b<M)
    (c : (1+t)*b+(1-t)*w<M) : w+b<M := by grind

theorem interpolate (z t a b : R) (ha : 0 ≤ z) (hb : 0 ≤ t)
    (u : R) (v : R) (au : u ≤ a) (bv : v ≤ b) : z*u+t*v ≤ z*a+t*b := by
  have h := OrderedRing.mul_le_mul_of_nonneg_left au ha
  have g := OrderedRing.mul_le_mul_of_nonneg_left bv hb
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem line (x y a b c d : R) :
    (x*a+y*b)*(x*c+y*d)=x*x*(a*c)+x*y*(a*d+b*c)+y*y*(b*d) := by grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem plane (x y a b c p q : R) :
    (x*x*a+x*y*b+y*y*c)*(x*p+y*q) =
    x*x*x*(a*p)+x*x*y*(a*q+b*p)+x*y*y*(b*q+c*p)+y*y*y*(c*q) := by grind

theorem lineTarget (x y z j : R) (h : x+y=1) :
    42-z*y+j*y*y =
      x*x*x*42+x*x*y*(126-z)+x*y*y*(126-2*z+j)+y*y*y*(42-z+j) := by grind

theorem strict (x y a b c d : R) (hx : 0 ≤ x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d) :
    0 < x*x*x*a+x*x*y*b+x*y*y*c+y*y*y*d := by
  have xx := OrderedRing.mul_nonneg hx hx
  have yy := OrderedRing.mul_pos hy hy
  have q := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg xx hx) ha
  have r := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg xx (show 0 ≤ y by grind)) hb
  have s := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hx (show 0 ≤ y*y by grind)) hc
  have t := OrderedRing.mul_pos (OrderedRing.mul_pos yy hy) hd
  grind

theorem priceLower (p w b u v m : R)
    (h : w+b=m) (k : u+v=m) (r : b ≤ w) (s : u ≤ v) :
    m ≤ 2*(p*w+(1-p)*b) ∨ m ≤ 2*(p*u+(1-p)*v) := by
  by_cases hp : 1 ≤ 2*p
  · have := OrderedRing.mul_le_mul_of_nonneg_left r (show 0 ≤ 2*p-1 by grind)
    grind
  · have := OrderedRing.mul_le_mul_of_nonneg_left s (show 0 ≤ 1-2*p by grind)
    grind

theorem halfPrice (w b : R) : 2*((1/2)*w+(1-1/2)*b)=w+b := by grind

theorem cubicBound (x y a b c d u z j : R)
    (hx : 0 ≤ x) (hy : 0 < y) (sum : x+y=1)
    (score : u ≤ x*x*x*a+x*x*y*b+x*y*y*c+y*y*y*d)
    (a0 : a ≤ 42) (a1 : b ≤ 126-z) (a2 : c ≤ 126-2*z+j) (a3 : d < 42-z+j) :
    u < 42-z*y+j*y*y := by
  have h := strict x y (42-a) (126-z-b) (126-2*z+j-c) (42-z+j-d)
    hx hy (by grind) (by grind) (by grind) (by grind)
  have ht := lineTarget x y z j sum
  grind

theorem balancedScale (k r y d e : R) (q : k*y=r) (v : 0 < r) :
    k*k*(42-(14*d/r)*y+(e/(r*r))*y*y)=42*k*k-14*d*k+e := by
  have a : r ≠ 0 := by grind
  have b : r*r ≠ 0 := by grind
  have c : (14*d/r)*r = 14*d := by grind
  have f : (e/(r*r))*(r*r) = e := by grind
  grind

theorem priceSharp (m w b u v p : R) (raw : w+b ≤ m)
    (hinge : u+v=m) (small : v ≤ u) (large : 1 ≤ 2*p) :
    w+b ≤ 2*(p*u+(1-p)*v) := by
  have := OrderedRing.mul_le_mul_of_nonneg_left small (show 0 ≤ 2*p-1 by grind)
  grind

end HalfRows
