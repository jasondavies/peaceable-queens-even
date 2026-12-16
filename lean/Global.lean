/- Weighted borders, explicit entry constants, and passage to the occupied sets. -/
namespace Global

open Std Lean.Grind
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem square (x : R) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact OrderedRing.mul_nonneg h h
  · exact OrderedRing.mul_nonneg_of_nonpos_of_nonpos (by grind) (by grind)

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

-- Conditions for the concentric square of side 12k.
theorem uniform (n k d : Nat) (h : 19800000000≤n) (a : n=12*k+2*d ∧ d≤3 ∨
    n+2*d=12*k ∧ d≤2) :
    (n=12*k+2*d ∧ 550000000*d≤k) ∨ (n+2*d=12*k ∧ 750000000*d≤k) := by omega

theorem firstSide (n k d : Nat) :
    (n=12*k+2*d → (550000000*d≤k ↔ 6600000002*d≤n)) ∧
    (n+2*d=12*k → (750000000*d≤k ↔ 8999999998*d≤n)) := by omega

theorem sideTable :
    ([2,4,6,8,10] : List Nat).map (fun r =>
       if r≤6 then 6600000002*(r/2) else 8999999998*((12-r)/2)) =
      [6600000002,13200000004,19800000006,17999999996,8999999998] := by decide

-- t is k times the quantity t in Paper I, with t*t = 140 at equality.
theorem firstMultiple (k t x j : R) (a : 6000≤k) (b : t*t=140)
    (c : 2*x≤83*t+32+j) (h : j*j≤8*t*t) :
    100000*275<k*k ∧ 137*x≤12*k ∧ 70000≤12*k := by
  have := squares 6000 k (by grind) a
  have := root (83*t) (983) (by grind) (by grind)
  have := root j (34) (by grind) (by grind)
  grind

theorem nearMultiple (k h t : R) (a : 1≤h) (u : 45000*h≤k)
    (b : t*t≤640*h*h+275) :
    100000*t*t<k*k ∧ 100*(83*t+32)≤12*k := by
  have := squares 45000 k (by grind) (by grind)
  have := squares (45000*h) k (by grind) u
  have := root (83*t) (k/10) (by grind) (by grind)
  grind

theorem tolerance (n k d : R) (a : 1≤d) (b : 550000000*d≤k)
    (c : n=12*k-2*d ∨ n=12*k+2*d) :
    545000≤n ∧ 45000*(n/545000)≤k ∧
    166*(n/2000)≤k := by grind

-- Paper I, Proposition 4.1 excludes r≥8 above this score.
theorem retained (n k d h u : R) (a : 1≤d) (p : 550000000*d≤k)
    (b : (n=12*k+2*d ∧ 7*n*n/48-h*h-(n*n-144*k*k)≤u) ∨
         (n=12*k-2*d ∧ 7*n*n/48-h*h≤u)) :
    21*k*k-42*d*k-h*h≤u := by
  have := scale (550000000*d) k d p (by grind)
  have := square d
  rcases b with ⟨r,g⟩|⟨r,g⟩ <;> rw [r] at g <;> grind

theorem coarseGuard (k d h : R) (a : 1≤d) (p : 550000000*d≤k)
    (b : 0≤h) (e : 166*h≤k) :
    42*d*k+h*h<144*k*k/3000000 := by
  have := scale (550000000*d) k k p (by grind)
  have := squares (166*h) k (by grind) e
  have := OrderedRing.mul_pos (show 0<k by grind) (show 0<k by grind)
  grind

-- Each of the a retained parallel lines can earn x by monochromatic pencils.
theorem linePrice (k a x : R) (i : 0<k) (j : 0≤x)
    (u : 11*k≤2*a) (p : a*x≤21*k*k) : 11*x≤42*k := by
  have := scale (11*k) (2*a) x u j
  apply Classical.byContradiction
  intro neg
  have := OrderedRing.mul_pos i (show 0<11*x-42*k by grind)
  grind

theorem initial (n k d h u : R) (a : 1≤d) (b : 550000000*d≤k) :
    (n=12*k+2*d → (7*n*n/48-h*h-4*d*(42*k/11)-4*d*d≤u ∨ 21*k*k≤u) →
        21*k*k-207*d*k/25-h*h≤u) ∧
    (n=12*k-2*d → 7*n*n/48-h*h≤u → 21*k*k-7*d*k-h*h≤u) := by
  have := scale (550000000*d) k d b (by grind)
  have := square d
  have := square h
  constructor <;> intro e <;> rw [e] <;> grind

-- Input bounds are in counts. Write t here for k times t₀ of the paper.
theorem directedEntry (k d h t j x : R) (a : 1≤d) (b : 550000000*d≤k)
    (u : 0≤h) (v : 45000*h≤k)
    (w : j*j≤8*t*t) (g : 2*x≤83*t+32+j) :
    (t*t≤640*(207*d*k/25+h*h)+275 →
      100000*t*t<k*k ∧ t≤631*k/200000 ∧ x≤113*(12*k)/10000 ∧ j≤3*(12*k)/4000) ∧
    (750000000*d≤k → t*t≤640*(7*d*k+h*h)+275 →
      t≤251*k/100000 ∧ x≤9*(12*k)/1000 ∧ j≤3*(12*k)/5000) := by
  have := scale (550000000*d) k k b (by grind)
  have := squares 550000000 k (by grind) (by grind)
  have := squares (45000*h) k (by grind) v
  constructor
  · intro r
    have := root t (631*k/200000) (by grind) (by grind)
    have := root j (9*k/1000) (by grind) (by grind)
    grind
  · intro l r
    have := scale (750000000*d) k k l (by grind)
    have := root t (251*k/100000) (by grind) (by grind)
    have := root j (9*k/1250) (by grind) (by grind)
    grind

-- Choose the cheapest majority lines. Their average is at most that
-- of the majority, and the two axes are charged before either changes.
theorem balancing (n a j x t : R) (pos : 0<n) (size : n≤2*a) (h : 0≤x)
    (mean : a*x≤j*t) : n*x≤2*j*t := by
  have := scale n (2*a) x size h
  have := OrderedRing.mul_pos pos pos
  grind

theorem cornerLoss (x y z : R) (i : 0≤x) (j : 0≤y) (h : x+y≤z) :
    4*x*y≤z*z := by
  have := square (x-y)
  have := squares (x+y) z (by grind) h
  grind

theorem shortfall (k h d : R) (a : 1≤d) (b : 550000000*d≤k)
    (u : 0≤h) (v : 45000*h≤k) : 84*d*k+2*h*h≤(12*k)*(12*k)/10000000 := by
  have := scale (550000000*d) k k b (by grind)
  have := squares (45000*h) k (by grind) v
  have := square k
  grind

-- After clipping let x and y be the larger and smaller agreement
-- fractions, b the number of changed bits divided by the side.
theorem squeeze (x y b e a c r : R) (small : 0≤r) (hi : 2*r≤1)
    (total : 7/24-e+a*b≤x+y) (colour : 7/48-e/2-c*b≤y)
    (balanced : x+y≤7/24+2*r*x) :
    ((1-2*r)*a-2*r*c)*b≤7*r/24+(1-r)*e := by
  have := scale (7/24-e+a*b) (x+y) (1-2*r) total (by grind)
  have := scale (7/48-e/2-c*b) y r colour small
  grind

theorem changes (b θ r : R) (bound :
    ((1-2*r)*(2/135-θ)-2*r*(1/4+θ))*b ≤ 7*r/24+(1-r)*(1/10000000+θ*θ/2)) :
    (θ=113/10000 → r=3/4000 → b≤23/250) ∧
    (θ=9/1000 → r=3/5000 → b≤1/25) := by
  constructor <;> intro h g <;> rw [h,g] at bound <;> grind

theorem weight (k a c w : R) (i : 0<k) (j : 0≤w)
    (p : 599*k≤100*a) (q : 599*k≤100*c) (u : w*a*c≤21*k*k) : w≤3/5 := by
  have s := scale (599*k) (100*a) c p (by grind)
  have r := scale (599*k) (100*c) k q (by grind)
  have := scale (k*k*599*599) (10000*a*c) w (by grind) j
  apply Classical.byContradiction
  intro g
  have := OrderedRing.mul_pos (show 0<w-3/5 by grind) (OrderedRing.mul_pos i i)
  have := OrderedRing.mul_pos i i
  grind

-- A removed line of the wrong colour can use only sum errors or axis errors.
theorem wrongLine (n d s w : R) (p : 0≤d) (b : 100000*d≤n)
    (c : 0≤s) (h : s≤23*n/250) (u : w≤3/5) :
    w*(113*n/10000+8*n/135+s+4*d)≤(1-w)*n/4 := by
  have := scale w (3/5) n u (by grind)
  have := scale w (3/5) (113*n/10000+8*n/135+s+4*d) u (by grind)
  grind

theorem borderCosts (n d : R) :
    (0≤d → 6600000000*d≤n →
      113*n/10000+20*n/135+23*n/250+100*d≤31*n/120) ∧
    (0≤d → 9000000000*d≤n →
      9*n/1000+n/4+10*n/135+n/25+100*d≤28*n/75) := by grind

theorem paid (n k d h u : R) :
    (n=12*k+2*d → 7*n*n/48-h*h-7*d*k-31*d*k/10≤u →
      21*k*k-31*d*k/10-h*h≤u) ∧
    (n=12*k-2*d → 7*n*n/48-h*h+7*d*k-112*d*k/25≤u →
      21*k*k-112*d*k/25-h*h≤u) := by
  have := square d
  constructor <;> intro g <;> rw [g] <;> grind

theorem sharpGuard (k h d t : R) (a : 1≤d) (b : 550000000*d≤k)
    (u : 0≤h) (v : 45000*h≤k)
    (p : t*t≤640*(31*d*k/10+h*h)+275 ∨
      (750000000*d≤k ∧ t*t≤640*(112*d*k/25+h*h)+275)) :
    100000*t*t<k*k ∧ 687*t/8≤7*k/40 := by
  have := scale (550000000*d) k k b (by grind)
  have := squares 550000000 k (by grind) (by grind)
  have := squares (45000*h) k (by grind) v
  rcases p with r|⟨l,r⟩
  · exact ⟨by grind, root (687*t/8) _ (by grind) (by grind)⟩
  · have := scale (750000000*d) k k l (by grind)
    exact ⟨by grind, root (687*t/8) _ (by grind) (by grind)⟩

-- The larger directed count is half the sum of the total disagreement
-- and the absolute net imbalance, which is at most j.
theorem transfer (k n d x t j : R) (a : 1≤d) (b : 550000000*d≤k)
    (c : 12*k-2*d≤n) (f : 687*t/8≤7*k/40)
    (v : 0≤t) (w : j*j≤8*t*t) (g : 2*x≤83*t+32+j+10*d) :
    137*x≤n ∧ 70000≤n := by
  have := square t
  have := root j (23*t/8) (by grind) (by grind)
  grind

theorem toLocal (e n h : R) (b : 70000≤n) (v : n=545000*h)
    (s : e*e≤750*(h*h+3/8)) : 100*e≤n := by
  have := squares 70000 n (by grind) b
  have := squares n (545000*h) (by grind) (by grind)
  have := squares (545000*h) n (by grind) (by grind)
  exact root (100*e) n (by grind) (by grind)


theorem localSize (e j h : R) (p : 0≤h) (b : e*e≤750*h*h)
    (q : 2*j*j≤105*h*h) : e≤28*h ∧ j≤29*h/4 := by
  have := square h
  exact ⟨root e _ (by grind) (by grind), root j _ (by grind) (by grind)⟩

theorem directed (e j h n l : R) (b : 4000*h≤n) (g : 0<h)
    (c : e≤28*h) (d : j≤29*h/4)
    (cost : (n-2*e)*l≤n*(e+j)) : l≤36*h := by
  have := square h
  have := scale (e+j) (141*h/4) n (by grind) (by grind)
  have := scale (2*e) (56*h) h (by grind) (by grind)
  have := scale (4000*h) n h b (by grind)
  apply Classical.byContradiction
  intro neg
  have := OrderedRing.mul_pos (show 0<n-2*e by grind) (show 0<l-36*h by grind)
  grind

theorem directedWidths (n h l : R) (v : 0≤n) (b : 4000*h≤n) (d : l≤n/98) :
    l+h/4 ≤ n/97 := by grind

theorem paidChanges (h z : R) (p : 0<h) (a : h*z/4≤2*h*h) :
    z≤8*h := by
  apply Classical.byContradiction
  intro neg
  have := OrderedRing.mul_pos p (show 0<z-8*h by grind)
  grind

theorem pencilCount (h z l p : R) (b : l≤36*h) (c : z≤8*h)
    (a : p≤z+14*(l+h/2)+2+4+8/3+4) : p≤519*h+13 := by grind

theorem capArea (x : R) (a : 0≤x) (b : x≤1) :
    (x*x+(1-x)*(1-x))/2≤1/2 := by
  have := OrderedRing.mul_nonneg a (show 0≤1-x by grind)
  grind

theorem area (h e p n b d : R) (v : 0≤n) (t : 0≤h) (k : 4000*h≤n)
    (l : e≤28*h) (m : p≤519*h+13)
    (s : b≤n*(51*e/100+p/4+2)) (u : d≤2*b+2*h*h) :
    d ≤ n*(289*h+11) := by
  have := scale e (28*h) n l v
  have := scale p (519*h+13) n m v
  have := scale (4000*h) n h k t
  have := OrderedRing.mul_nonneg v t
  grind

-- Area in a given orientation, from the joint colour counts.
theorem threeStates (occupied reference matched opposite outside missing : R)
    (h : occupied = matched+opposite+outside)
    (g : reference = matched+opposite+missing) :
    opposite+outside+missing = occupied+reference-2*matched-opposite := by grind

-- The exact comparison of the affine area formulas.
theorem envelope (s t a b k : R) (h : 57≤k) (v : s≤a)
    (start : 57*s+t≤57*a+b) : s*k+t≤a*k+b := by
  have := scale s a (k-57) v (by grind)
  grind

theorem nearest (n d e : R) (apart : 7*n*n/24 ≤ d+e)
    (close : (40≤n ∧ d≤17*n/3) ∨ 2*d<7*n*n/24) : d<e := by
  rcases close with h | h
  · have := scale 40 n n h.1 (by grind)
    grind
  · grind

theorem areas (n h d : R) (v : 0≤n) (t : 0≤h)
    (u : 3/8 ≤ h*h)
    (ends : d≤17*n/3 ∨ (1≤h ∧ d≤n*(289*h+11))) : d≤300*n*h := by
  have g : 1/2≤h := by
    have := root (1/2) h t (by grind)
    exact this
  have := scale (1/2) h n g v
  rcases ends with a|⟨b,c⟩
  · grind
  · have := scale 1 h n b v
    grind


-- A nearly full placement has small total excess, even when the
-- second army is larger. Work on the comparison square first.
theorem priceFloor (a b k p : R) (lo : 1≤k) (w : 0≤p)
    (u : 11*k≤2*a) (v : 11*k≤2*b) (best : p*a*b≤21*k*k+1) : 4*p≤3 := by
  have := squares 1 k (by grind) lo
  have := scale (11*k) (2*a) b u (by grind)
  have := scale (11*k) (2*b) k v (by grind)
  have := scale (121*k*k) (4*a*b) p (by grind) w
  apply Classical.byContradiction
  intro g
  have := OrderedRing.mul_pos (show 0<4*p-3 by grind) (show 0<k*k by grind)
  grind

theorem totalExcess (x y p t f : R) (a : t-f≤x) (b : t-f≤y)
    (c : 1≤4*p) (d : 4*p≤3) (h : p*x+(1-p)*y≤t+1) :
    x+y≤2*t+2*f+4 := by
  have := scale (t-f) x (4*p-1) a (by grind)
  have := scale (t-f) y (3-4*p) b (by grind)
  grind

theorem occupied (k n d h u : R) (i : 6000≤k) (a : 0≤d) (b : 550000000*d≤k)
    (g : 12*k-2*d≤n) (v : 0≤h) (l : 2000*h≤n)
    (s : u≤42*k*k+2*(42*d*k+h*h)+4+48*k*d+4*d*d) : u≤73*n*n/250 := by
  have := squares 6000 k (by grind) i
  have := squares (12*k-2*d) n (by grind) g
  have := squares (2000*h) n (by grind) l
  have := scale (550000000*d) k k b (by grind)
  have := scale (550000000*d) k d b a
  grind

theorem meanArea (a u d : R) (v : 0≤a) (c : u≤73*a/250)
    (h : d≤u+7*a/24-3*(u-7*a/36)/8) : d≤137*a/250 := by grind

theorem fullArea (n h d : R) (v : 0≤n)
    (s : (d≤137*n*n/250 ∧ n≤545000*h) ∨ (d≤n*n ∧ n≤2000*h)) :
    d≤300000*n*h := by
  have := square n
  rcases s with ⟨a,b⟩|⟨a,b⟩
  · have := scale n (545000*h) n b v
    grind
  · have := scale n (2000*h) n b v
    grind

end Global
