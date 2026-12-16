/- Ordered pairs, pricing, all-population comparison and the joint-pencil potential. -/
namespace Orientation

def total {A : Type} (xs : List A) (f : A → Int) : Int := (xs.map f).sum

theorem addTotals {A : Type} (xs : List A) (f g : A → Int) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change f x + g x + total xs _ = f x + total xs f + (g x + total xs g)
    rw [ih]
    omega

theorem mulTotal {A : Type} (xs : List A) (a : Int) (f : A → Int) :
    total xs (fun i => a * f i) = a * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change a * f x + total xs _ = a * (f x + total xs f)
    rw [ih, Int.mul_add]

theorem totalConst {A : Type} (xs : List A) (a : Int) :
    total xs (fun _ => a) = (xs.length : Int) * a := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change a + total xs (fun _ => a) = _
    rw [ih]
    simp only [List.length_cons, Int.natCast_add, Int.natCast_one]
    grind

theorem totalLE {A : Type} (xs : List A) (f g : A → Int)
    (h : ∀ i, i ∈ xs → f i ≤ g i) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    exact Int.add_le_add (h x (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem totalNonpos {A : Type} (xs : List A) (f : A → Int)
    (h : ∀ i, i ∈ xs → f i ≤ 0) : total xs f ≤ 0 := by
  have k := totalLE xs f (fun _ => 0) h
  rw [totalConst, Int.mul_zero] at k
  exact k

theorem totalsEqual {A : Type} (xs : List A) (f g : A → Int)
    (h : ∀ i, f i = g i) : total xs f = total xs g := by rw [funext h]

theorem reordered {A : Type} {xs ys : List A} (f : A → Int)
    (h : xs.Perm ys) : total xs f = total ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [total, List.map_cons, List.sum_cons] at *; rw [ih]
  | swap => simp [total]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem projectionLaw {A B : Type} (xs : List A) (ys : List B)
    (u : A → B) (f : B → Int) (hp : (xs.map u).Perm ys) :
    total xs (fun x => f (u x)) = total ys f := by
  simpa [total, Function.comp_def] using reordered f hp

def sig (k x y : Nat) := if x+y < k then x+y else x+y-k
def dif (k x y : Nat) := if y ≤ x then x-y else x+k-y

theorem involution (k x y : Nat) (hx : x<k) (hy : y<k) :
    sig k x y < k ∧ dif k x y < k ∧ dif k x (dif k x y) = y ∧
    sig k x (dif k y x) = y ∧ dif k (sig k x y) x = y := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold sig; split <;> omega
  · unfold dif; split <;> omega
  · unfold dif; split <;> split <;> omega
  · unfold sig dif; split <;> split <;> omega
  · unfold sig dif; split <;> split <;> omega

theorem mapOn {A B : Type} (xs : List A) (f : A → B)
    (h : xs.Nodup) (inj : ∀ i, i ∈ xs → ∀ j, j ∈ xs → f i = f j → i = j) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_, ih h.2 (fun i hi j hj => inj i (by simp [hi]) j (by simp [hj]))⟩
    intro e
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp e
    have hh := inj i (by simp [hi]) a (by simp) eq
    exact h.1 (hh ▸ hi)

theorem permMap (k : Nat) (f g : Nat → Nat)
    (h : ∀ i, i < k → f i < k ∧ g i < k ∧ f (g i) = i ∧ g (f i) = i) :
    ((List.range k).map f).Perm (List.range k) := by
  have nd := mapOn (List.range k) f List.nodup_range (by
    intro i hi j hj eq
    have a := (h i (List.mem_range.mp hi)).2.2.2
    have b := (h j (List.mem_range.mp hj)).2.2.2
    rw [eq] at a
    exact a.symm.trans b)
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro a
  rw [List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact (h i (List.mem_range.mp hi)).1
  · intro ha
    exact ⟨g a,List.mem_range.mpr (h a ha).2.1,(h a ha).2.2.1⟩

theorem pencils (k x : Nat) (hx : x < k) :
    ((List.range k).map (sig k x)).Perm (List.range k) ∧
    ((List.range k).map (dif k x)).Perm (List.range k) := by
  constructor
  · apply permMap k _ (fun y => dif k y x)
    intro y hy
    obtain ⟨a,_,_,b,c⟩ := involution k x y hx hy
    exact ⟨a,(involution k y x hy hx).2.1,b,c⟩
  · apply permMap k _ (dif k x)
    intro y hy
    obtain ⟨_,a,b,_,_⟩ := involution k x y hx hy
    exact ⟨a,a,b,b⟩

def cost (k x : Nat) (s d : Nat → Int) (y : Nat) := s (sig k x y) + d (dif k x y)

theorem costTotal (k x : Nat) (s d : Nat → Int) (hx : x < k) :
    total (List.range k) (cost k x s d) =
      total (List.range k) s + total (List.range k) d := by
  obtain ⟨hs,hd⟩ := pencils k x hx
  unfold cost
  rw [addTotals, projectionLaw _ _ _ _ hs, projectionLaw _ _ _ _ hd]

theorem ordered (k x z : Nat) (hx : x < k) (hz : z < k) (h : x ≤ z) (j : k ≤ x+z) :
    k-1-z ≤ k-1-x ∧ (k-1-z)+(k-1-x) < k := by omega

def phase (k x y : Nat) := (if x+y < k then 0 else 2) + (if y ≤ x then 0 else 1)
def sumSlot (x z s : Nat) := if z ≤ s then 0 else if x ≤ s then 1 else 2
def difSlot (x z d : Nat) := if d ≤ x then 0 else if d ≤ z then 1 else 2

theorem slots (k x z y : Nat) (h : x ≤ z) (hz : z < k) (hy : y < k) :
    sumSlot x z (sig k x y) = (if y < z-x then 1 else if x+y < k then 0 else 2) ∧
    difSlot x z (dif k x y) = (if k ≤ y+(z-x) then 1 else if y ≤ x then 0 else 2) ∧
    sumSlot x z (sig k z y) = (if k ≤ y+(z-x) then 1 else if z+y < k then 0 else 2) ∧
    difSlot x z (dif k z y) = (if y < z-x then 1 else if y ≤ z then 0 else 2) := by
  unfold sumSlot difSlot sig dif
  repeat' apply And.intro
  all_goals grind

def cases13 : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(0,0,0,0,0,0), (0,0,1,0,0,1), (1,0,0,2,0,0), (1,0,1,2,0,1),
   (1,1,0,2,0,2), (1,2,0,1,1,0), (1,2,0,2,2,0), (1,2,1,1,1,1),
   (1,2,1,2,2,1), (1,3,0,1,1,2), (1,3,0,2,2,2),
   (3,3,2,1,1,2), (3,3,2,2,2,2)]

theorem thirteen (k x z y : Nat) (ord : x ≤ z) (top : x+z < k) (hy : y < k) :
    (phase k x y, phase k z y, sumSlot x z (sig k x y), difSlot x z (dif k x y),
       sumSlot x z (sig k z y), difSlot x z (dif k z y)) ∈ cases13 := by
  obtain ⟨a,b,c,d⟩ := slots k x z y ord (by omega) hy
  rw [a,b,c,d]
  unfold phase
  by_cases a0 : y < z-x <;> by_cases b0 : k ≤ y+(z-x) <;>
    by_cases c0 : x+y < k <;> by_cases d0 : z+y < k <;>
    by_cases e0 : y ≤ x <;> by_cases f0 : y ≤ z
  all_goals first | omega | (simp only [a0,b0,c0,d0,e0,f0, ↓reduceIte]; decide)

theorem reflection (i j h l : Int) :
    (11-i)+j+l=23-(12+i-j-l) ∧ 12+(11-i)-j-h=23-(i+j+h) ∧
    i+(11-j)+(1-l)=12+i-j-l ∧ 12+i-(11-j)-(1-h)=i+j+h := by omega

def spin (s : Bool) : Int := if s then 1 else -1

theorem whiteEdge (a : Int) (x y : Bool) :
    (if x && y then 4*a else 0) =
        2*a + a*spin x + a*spin y - (if x = y then 0 else 2*a) := by
  cases x <;> cases y <;> simp [spin] <;> omega

theorem blackEdge (b : Int) (x y : Bool) :
    (if !x && !y then 4*b else 0) =
        2*b - b*spin x - b*spin y - (if x = y then 0 else 2*b) := by
  cases x <;> cases y <;> simp [spin] <;> omega

theorem flowEdge (a z : Int) (x y : Bool) (lo : -a ≤ z) (hi : z ≤ a) :
    -(if x = y then 0 else 2*a) ≤ z*spin y - z*spin x := by
  cases x <;> cases y <;> simp [spin] <;> omega

theorem load (v : Int) (x : Bool) :
    v*spin x ≤ (if v < 0 then -v else v) := by
  cases x <;> simp [spin] <;> split <;> omega

theorem splitPin (v p : Int) (x : Bool) :
    (v + p*spin x)*spin x - p = v*spin x := by
  cases x <;> simp [spin] <;> omega

theorem updateEdge (f a d : Int) (lo : -a ≤ f)
    (size : 0 ≤ d ∧ d ≤ a-f) : -a ≤ f+d ∧ f+d ≤ a := by omega

theorem complement (x : Bool) : spin (!x) = -spin x := by cases x <;> decide

theorem offsetReflection (k x y : Nat) (h : x<k) :
    ((k-1-x)+y < k ↔ y ≤ x) ∧ (y ≤ k-1-x ↔ x+y < k) := by omega

theorem appendTotal {A : Type} (xs ys : List A) (f : A → Int) :
    total (xs ++ ys) f = total xs f + total ys f := by
  simp [total]

theorem compose {A B : Type} (xs : List A) (f : A → B) (g : B → Int) :
    total xs (fun i => g (f i)) = total (xs.map f) g := by
  simp [total, Function.comp_def]

theorem transpose {A B : Type} (xs : List A) (ys : List B) (f : A → B → Int) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = total ys (fun _ => 0)
    rw [totalConst,Int.mul_zero]
  | cons a xs ih =>
    change total ys (f a) + total xs (fun x => total ys (f x)) =
      total ys (fun y => f a y + total xs (fun x => f x y))
    rw [ih,addTotals]

theorem filterTotal (xs : List Nat) (b : Nat → Bool) (f : Nat → Int) :
    total (xs.filter b) f + total (xs.filter fun i => !b i) f = total xs f := by
  rw [←appendTotal]
  exact reordered f (List.filter_append_perm b xs)

def valid (xs : List Nat) (j : Nat → Int) (p : Nat × Nat) : Prop :=
  p.1 ∈ xs ∧ p.2 ∈ xs ∧
    ((p.1 = p.2 ∧ j p.1 = 0) ∨ (0 < j p.1 ∧ j p.2 < 0))

def left (j : Nat → Int) (m : Int) (p : Nat × Nat) :=
  if j p.1 = 0 then m else -(j p.2)
def right (j : Nat → Int) (p : Nat × Nat) := j p.1
def usePair (j : Nat → Int) (m : Int) (p : Nat × Nat) (f : Nat → Int) :=
  left j m p * f p.1 + right j p * f p.2

def covers (xs : List Nat) (j : Nat → Int) (m : Int) (ps : List (Nat × Nat)) : Prop :=
  ∀ f : Nat → Int, total ps (fun p => usePair j m p f) = m*total xs f

theorem flatTotal {A B : Type} (xs : List A) (ys : A → List B) (f : B → Int) :
    total (xs.flatMap ys) f = total xs (fun i => total (ys i) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, appendTotal, ih]
    rfl

theorem onlyZero (xs : List Nat) (j : Nat → Int)
    (h : ∀ x, x ∈ xs → 0 < j x) : 0 ≤ total xs j ∧ (total xs j = 0 → xs = []) := by
  induction xs with
  | nil => exact ⟨Int.le_refl _,fun _ => rfl⟩
  | cons x xs ih =>
    have v := (ih (fun i hi => h i (by simp [hi]))).1
    have u := h x (by simp)
    change 0 ≤ j x + total xs j ∧ (j x + total xs j = 0 → _)
    constructor <;> omega

theorem zeroTotal (xs : List Nat) (j : Nat → Int)
    (h : ∀ x, x ∈ xs → j x = 0) : total xs j = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change j x + total xs j = 0
    rw [h x (by simp), ih (fun i hi => h i (by simp [hi])), Int.zero_add]

theorem mixedTotal (xs ys : List Nat) (j f : Nat → Int) (m : Int)
    (h : ∀ i, i ∈ xs → 0 < j i) :
    total (xs.flatMap (fun i => ys.map (fun y => (i,y)))) (fun p => usePair j m p f) =
    (-total ys j)*total xs f + total xs j * total ys f := by
  rw [flatTotal]
  induction xs with
  | nil =>
    change 0 = (-total ys j)*0+0*total ys f
    grind
  | cons x xs ih =>
    change total (ys.map (fun y => (x,y))) (fun p => usePair j m p f) +
       total xs (fun i => total (ys.map (fun y => (i,y))) (fun p => usePair j m p f)) =
       (-total ys j)*(f x+total xs f) + (j x+total xs j)*total ys f
    rw [ih (fun i hi => h i (by simp [hi])), ←compose]
    have hh : j x ≠ 0 := by have := h x (by simp); omega
    have step (y) : usePair j m (x,y) f = (-f x)*j y + j x*f y := by
      simp [usePair,left,right,hh]
      grind
    rw [totalsEqual ys _ _ step, addTotals, mulTotal, mulTotal]
    grind

theorem centreTotal (xs : List Nat) (j f : Nat → Int) (m : Int)
    (h : ∀ i, i ∈ xs → j i = 0) :
    total (xs.map (fun x => (x,x))) (fun p => usePair j m p f) = m*total xs f := by
  induction xs with
  | nil => change 0 = m*0; grind
  | cons x xs ih =>
    change usePair j m (x,x) f +
        total (xs.map (fun y => (y,y))) (fun p => usePair j m p f) = m*(f x+total xs f)
    rw [ih (fun i hi => h i (by simp [hi])),Int.mul_add]
    simp [usePair,left,right,h x (by simp)]

theorem decompose (xs : List Nat) (j : Nat → Int) (bal : total xs j = 0) :
    ∃ m ps, 0 < m ∧ covers xs j m ps ∧ ∀ p, p ∈ ps → valid xs j p := by
  let c := fun i => decide (j i = 0)
  let r := fun i => decide (0 < j i)
  let zero := xs.filter c
  let nz := xs.filter (fun i => !c i)
  let pos := nz.filter r
  let neg := nz.filter (fun i => !r i)
  let mm := total pos j
  let m := max mm 1
  have hc (i) (h : i ∈ zero) : i ∈ xs ∧ j i = 0 := by
    simpa [zero,c] using h
  have hp (i) (h : i ∈ pos) : i ∈ xs ∧ 0 < j i := by
    simp [pos,nz,c,r] at h
    exact ⟨h.1, by omega⟩
  have hn (i) (h : i ∈ neg) : i ∈ xs ∧ j i < 0 := by
    simp [neg,nz,c,r] at h
    exact ⟨h.1, by omega⟩
  have split (f : Nat → Int) : total zero f + (total pos f + total neg f) = total xs f := by
    rw [show total pos f + total neg f = total nz f from filterTotal nz r f]
    exact filterTotal xs c f
  have hzero := zeroTotal zero j (fun i h => (hc i h).2)
  have e := split j
  have he : total pos j = -total neg j := by omega
  have p := onlyZero pos j (fun i h => (hp i h).2)
  have n := onlyZero neg (fun i => (-1)*j i) (fun i h => by have := (hn i h).2; omega)
  rw [mulTotal] at n
  refine ⟨m,zero.map (fun i => (i,i)) ++ pos.flatMap (fun i => neg.map (fun y => (i,y))),
    by unfold m; omega, ?_, ?_⟩
  · intro f
    rw [appendTotal, centreTotal zero j f m (fun i h => (hc i h).2),
      mixedTotal pos neg j f m (fun i h => (hp i h).2), ←he, ←split]
    by_cases b : total pos j = 0
    · have po := p.2 b
      have ne := n.2 (by omega)
      simp [po,ne,total]
    · have u : m=total pos j := by unfold m mm; omega
      rw [u]
      grind
  · intro a ha
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact ⟨(hc i hi).1,(hc i hi).1,.inl ⟨rfl,(hc i hi).2⟩⟩
    · obtain ⟨x,hx,hb⟩ := List.mem_flatMap.mp h
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
      exact ⟨(hp x hx).1,(hn y hy).1,.inr ⟨(hp x hx).2,(hn y hy).2⟩⟩

def charge (k : Nat) (s d : Nat × Nat → Nat → Int) (p : Nat × Nat) (y : Nat) :=
  cost k p.1 (s p) (d p) y + (-1)*cost k p.2 (s p) (d p) y

theorem chargeZero (k : Nat) (s d : Nat × Nat → Nat → Int)
    (p : Nat × Nat) (hp : p.1 < k) (hq : p.2 < k) :
    total (List.range k) (charge k s d p) = 0 := by
  unfold charge
  rw [addTotals,mulTotal,costTotal k p.1 _ _ hp,costTotal k p.2 _ _ hq]
  omega

def grid {A B : Type} (xs : List A) (ys : List B) (f : A → B → Int) :=
  total xs (fun i => total ys (f i))

theorem gridAdd {A B : Type} (xs : List A) (ys : List B) (f g : A → B → Int) :
    grid xs ys (fun a b => f a b + g a b) = grid xs ys f + grid xs ys g := by
  simp only [grid,addTotals]

theorem gridMul {A B : Type} (xs : List A) (ys : List B) (c : Int) (f : A → B → Int) :
    grid xs ys (fun a b => c * f a b) = c * grid xs ys f := by
  simp only [grid,mulTotal]

theorem centre (k : Nat) (K : Nat → Nat → Int) :
    grid (List.range k) (List.range k) (fun x y => K x y + (-42)) =
    grid (List.range k) (List.range k) K - 42*k*k := by
  rw [gridAdd]
  unfold grid
  rw [show total (List.range k) (fun _ => total (List.range k) (fun _ => -42)) =
    (k:Int)*(k*(-42)) from by simp only [totalConst,List.length_range]]
  grind

def productMass (i : Nat → Int) (p : Nat × Nat) := i p.1 * (-i p.2)

def fee (k : Nat) (i j : Nat → Int) (n : Int) (s d : Nat × Nat → Nat → Int)
    (a b : Nat × Nat) :=
  productMass i a * usePair j n b (charge k s d a)

theorem feeZero (k : Nat) (i j : Nat → Int) (n : Int) (s d : Nat × Nat → Nat → Int)
    (p q : List (Nat × Nat)) (hp : ∀ a, a ∈ p → valid (List.range k) i a)
    (hq : covers (List.range k) j n q) :
    grid p q (fee k i j n s d) = 0 := by
  let f := fun a => total q (fee k i j n s d a)
  have h (a) (ha : a ∈ p) : f a = 0 := by
    unfold f fee
    rw [mulTotal, hq (charge k s d a),chargeZero k s d a (List.mem_range.mp (hp a ha).1)
      (List.mem_range.mp (hp a ha).2.1),Int.mul_zero,Int.mul_zero]
  change total p f = 0
  have hz : total p (fun _ => 0) = 0 := by rw [totalConst, Int.mul_zero]
  exact Int.le_antisymm (totalNonpos _ _ fun a ha => by rw [h a ha]; exact Int.le_refl _)
    (hz ▸ totalLE p (fun _ => 0) f (fun a ha => by rw [h a ha]; exact Int.le_refl _))

def box (i j : Nat → Int) (m n : Int) (K : Nat → Nat → Int) (a b : Nat × Nat) :=
  usePair i m a (fun x => usePair j n b (K x))

theorem boxes (k : Nat) (i j : Nat → Int) (m n : Int) (p q : List (Nat × Nat))
    (K : Nat → Nat → Int) (hp : covers (List.range k) i m p)
    (hq : covers (List.range k) j n q) :
    grid p q (box i j m n K) = n*(m*grid (List.range k) (List.range k) K) := by
  have h (a : Nat × Nat) : total q (box i j m n K a) =
      n*usePair i m a (fun x => total (List.range k) (K x)) := by
    change total q (fun b =>
      left i m a * usePair j n b (K a.1) + right i a * usePair j n b (K a.2)) = _
    rw [addTotals, mulTotal, mulTotal, hq (K a.1), hq (K a.2)]
    unfold usePair
    grind
  unfold grid
  rw [totalsEqual p _ _ h, mulTotal, hp (fun i => total (List.range k) (K i))]

-- At a mixed pair the low word has deviation u and the high word has
-- deviation -v. The two prices act with opposite signs after weighting.
theorem pairIdentity (u v a b f g : Int) :
    v*(a+u*f)+u*(b+(-v)*g) = v*a+u*b+(u*v)*(f+(-1)*g) := by grind

theorem cornerIdentity (j : Nat → Int) (m : Int) (p : Nat × Nat)
    (f g : Nat → Int) :
    usePair j m p (fun x => f x + j x*g x) =
    usePair j m p f + productMass j p*(g p.1+(-1)*g p.2) := by
  unfold usePair left right productMass
  split <;> grind

theorem direction (x y r s : Int) : y*r + x*s = x*s + y*r := by omega

theorem independent (u v a b x y : Int) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : a ≤ x) (hb : b ≤ y) (hc : v*x+u*y ≤ 0) : v*a+u*b ≤ 0 := by
  have h := Int.mul_le_mul_of_nonneg_left ha hv
  have g := Int.mul_le_mul_of_nonneg_left hb hu
  omega

theorem canDiscard (x y x0 y0 : Int) (hx : x ≤ x0) (hy : y ≤ y0) (h : 0 < x+y) :
    0 < x+y0 ∧ 0 < x0+y := by omega

def adjusted (k : Nat) (D : Int) (i j : Nat → Int) (m n : Int) (K : Nat → Nat → Int)
    (s d u v : Nat × Nat → Nat → Int) (a b : Nat × Nat) :=
  4*D*box i j m n (fun x y => K x y + (-42)) a b +
    fee k i j n s d a b + fee k j i m u v b a

theorem cancelPositive (x y : Int) (hx : 0 < x) (h : x*y ≤ 0) : y ≤ 0 := by
  exact Int.le_of_mul_le_mul_left (Int.le_trans h (show 0 ≤ x*0 by omega)) hx

theorem board (k : Nat) (D : Int) (K : Nat → Nat → Int) (i j : Nat → Int)
    (s d u v : Nat × Nat → Nat → Int) (hd : 0 < D)
    (ri : total (List.range k) i = 0) (cj : total (List.range k) j = 0)
    (bound : ∀ m n, 0 < m → 0 < n → ∀ a b, valid (List.range k) i a →
       valid (List.range k) j b → adjusted k D i j m n K s d u v a b ≤ 0) :
    grid (List.range k) (List.range k) K ≤ 42*k*k := by
  obtain ⟨m,p,hm,hp,rp⟩ := decompose _ i ri
  obtain ⟨n,q,hn,hq,cq⟩ := decompose _ j cj
  have h : grid p q (adjusted k D i j m n K s d u v) ≤ 0 :=
    totalNonpos p _ (fun a ha => totalNonpos q _ (fun b hb =>
      bound m n hm hn a b (rp a ha) (cq b hb)))
  have hc : grid p q (fun a b => fee k j i m u v b a) = 0 :=
    (transpose q p (fee k j i m u v)).symm.trans (feeZero k j i m u v q p cq hp)
  unfold adjusted at h
  rw [gridAdd, gridAdd, gridMul, boxes k i j m n p q _ hp hq, centre,
    feeZero k i j n s d p q rp hq, hc, Int.add_zero, Int.add_zero] at h
  have ht := cancelPositive m _ hm (cancelPositive n _ hn (cancelPositive (4*D) _ (by omega) h))
  omega

theorem shifted (k x y : Nat) (hx : x < k) (hy : y < k) :
    phase (5*k) (5*x+2) (5*y+1) = phase k x y ∧
    sig (5*k) (5*x+2) (5*y+1) = 5*sig k x y+3 ∧
    dif (5*k) (5*x+2) (5*y+1) = 5*dif k x y+1 ∧
    dif (5*k) (5*y+1) (5*x+2) = 5*k-(5*dif k x y+1) := by
  unfold phase sig dif
  repeat' apply And.intro
  all_goals grind

theorem flipColumn (k x y : Nat) (hx : 0 < x) (hy : 0 < y)
    (hu : y < k) (ne : x ≠ y) (ns : x+y ≠ k) :
    sig k x (k-y) = dif k x y ∧ dif k x (k-y) = sig k x y ∧
    phase k x (k-y) = (if y ≤ x then 2 else 0) + (if x+y < k then 1 else 0) := by
  unfold sig dif phase
  repeat' apply And.intro
  all_goals grind

theorem flipRow (k x y : Nat) (hx : 0 < x) (ht : x < k) (hy : 0 < y)
    (hu : y < k) (ne : x ≠ y) (ns : x+y ≠ k) :
    sig k (k-x) y = k-dif k x y ∧ dif k (k-x) y = k-sig k x y ∧
    phase k (k-x) y = (if y ≤ x then 0 else 2) + (if x+y < k then 0 else 1) := by
  unfold sig dif phase
  repeat' apply And.intro
  all_goals grind

theorem transposed (k x y : Nat) (hx : x < k) (hy : y < k) (ne : x ≠ y) :
    sig k y x = sig k x y ∧ dif k y x = k-dif k x y ∧
    phase k y x = (if x+y < k then 0 else 2) + (if y ≤ x then 1 else 0) := by
  unfold sig dif phase
  repeat' apply And.intro
  all_goals grind

theorem differenceClass (x z d : Nat) (ord : x ≤ z) (a : x ≠ d) (b : z ≠ d) :
    sumSlot x z d = 2 - difSlot x z d := by
  unfold sumSlot difSlot
  grind

theorem physicalTranspose (i j l : Int) :
    12+j-i-(1-l) = 23-(12+i-j-l) := by omega

theorem colours (x : Bool) (c q : Int) :
    (-c)*(q*spin (!x)) = c*(q*spin x) := by
  rw [complement]
  grind

def four (u v g h a b c d : Int) : Int :=
  v*(h*a+g*b)+u*(h*c+g*d)

theorem twoStages (u v g h a b c d : Int) :
    four u v g h a b c d = h*(v*a+u*c)+g*(v*b+u*d) := by
  unfold four
  grind

theorem independentColumns (u v g h a b c d l r : Int)
    (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hl : v*a+u*c ≤ l) (hr : v*b+u*d ≤ r) (ok : h*l+g*r ≤ 0) :
    four u v g h a b c d ≤ 0 := by
  rw [twoStages]
  exact independent g h _ _ l r hg hh hl hr ok

theorem swapColumns (u v g h a b c d : Int) :
    four u v g h a b c d = four u v h g b a d c := by
  unfold four
  grind

theorem swapRows (u v g h a b c d : Int) :
    four u v g h a b c d = four v u g h c d a b := by
  unfold four
  grind

theorem transposeFour (u v g h a b c d : Int) :
    four u v g h a b c d = four g h u v a c b d := by
  unfold four
  grind

theorem opposedTranspose (u v g h a b c d : Int) :
    four u v h g a b c d = four g h v u d b c a := by
  unfold four
  grind

theorem normalizedCharges (u v g h a b c d x y w z : Int) :
    four u v g h (u*a+g*x) (u*b-h*y) (-v*c+g*w) (-v*d-h*z) =
    u*v*(h*(a-c)+g*(b-d)) + g*h*(v*(x-y)+u*(w-z)) := by
  unfold four
  grind

theorem weightsPositive (u v g h : Int) (hu : 0 < u) (hv : 0 < v)
    (hg : 0 < g) (hh : 0 < h) :
    0 < v*h ∧ 0 < v*g ∧ 0 < u*h ∧ 0 < u*g := by
  exact ⟨Int.mul_pos hv hh, Int.mul_pos hv hg, Int.mul_pos hu hh, Int.mul_pos hu hg⟩

theorem cornerUpper (u v g h a b c d e f i j : Int)
    (hu : 0 < u) (hv : 0 < v) (hg : 0 < g) (hh : 0 < h)
    (ha : a ≤ e) (hb : b ≤ f) (hc : c ≤ i) (hd : d ≤ j) :
    four u v g h a b c d ≤ four u v g h e f i j := by
  have ⟨p,q,r,s⟩ := weightsPositive u v g h hu hv hg hh
  have A := Int.mul_le_mul_of_nonneg_left ha (Int.le_of_lt p)
  have B := Int.mul_le_mul_of_nonneg_left hb (Int.le_of_lt q)
  have C := Int.mul_le_mul_of_nonneg_left hc (Int.le_of_lt r)
  have D := Int.mul_le_mul_of_nonneg_left hd (Int.le_of_lt s)
  unfold four
  grind

theorem phaseOptions (p q : Nat)
    (s t x y : Nat) (h : (p,q,s,t,x,y) ∈ cases13) :
    (p=0 ∧ q=0) ∨ (p=1 ∧ q=0) ∨ (p=1 ∧ q=1) ∨
    (p=1 ∧ q=2) ∨ (p=1 ∧ q=3) ∨ (p=3 ∧ q=3) := by
  simp [cases13] at h
  grind

theorem classCount :
    (804:Nat)*805/2-396*397/2 = 245004 ∧
    (1586:Nat)*1586-792*792 = 1843134+35222+9776 ∧
    (9776:Nat)*328+9776*9777/2 = 50996504 := by decide

theorem centredOrMixed (a b : Nat) (hl : a < 6) (hr : 6 < b) :
    (a=5 ∧ b=7) ∨ a<5 ∨ 7<b := by omega

theorem positiveWeights (a b : Int)
    (h : 0≤a ∧ a<6) (e : 6<b ∧ b≤12) :
    1 ≤ 6-a ∧ 6-a ≤ 6 ∧ 1 ≤ b-6 ∧ b-6 ≤ 6 := by omega

theorem commonUnit (a : Int) (h : 1 ≤ a ∧ a ≤ 6) :
    (60 / a)*a = 60 ∧ 1 ≤ 60 / a := by
  have z : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases z with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem ratios (g h a b : Int)
    (hg : 1 ≤ g ∧ g ≤ 6) (hh : 1 ≤ h ∧ h ≤ 6) :
    (g*h)*((60/g)*a+(60/h)*b) = 60*(h*a+g*b) := by
  have x := (commonUnit _ hg).1
  have y := (commonUnit _ hh).1
  calc
    _ = h*a*(60/g*g)+g*b*(60/h*h) := by grind
    _ = _ := by rw [x,y]; grind

theorem testRatio (g h a b : Int)
    (hg : 1 ≤ g ∧ g ≤ 6) (hh : 1 ≤ h ∧ h ≤ 6)
    (hs : (60/g)*a+(60/h)*b ≤ 0) :
    h*a+g*b ≤ 0 := by
  have hn := Int.mul_nonneg (show 0 ≤ g by omega) (show 0 ≤ h by omega)
  have t := Int.mul_le_mul_of_nonneg_left hs hn
  rw [ratios _ _ _ _ hg hh, Int.mul_zero] at t
  omega

theorem filterLow (x y l r : Int) (h : x ≤ l) (e : y ≤ r)
    (q : x+r ≤ 0 ∨ l+y ≤ 0) : x+y ≤ 0 := by omega

theorem sortedStop (a b x y : Int) (h : x ≤ a) (e : y ≤ b)
    (q : a+b ≤ 0) : x+y ≤ 0 := by omega

theorem tighten (x y a b : Int) (p : x ≤ a) (q : y ≤ b)
    (s : a+b ≤ 0 ∨ x+b ≤ 0 ∨ x+y ≤ 0) : x+y ≤ 0 := by omega

-- The guide transport is feasible after any change of the two prices.
def mag (x : Int) := if x < 0 then -x else x

theorem triangle (u v : Int) : mag (u+v) ≤ mag u + mag v := by
  unfold mag
  split <;> split <;> split <;> omega

theorem reverseMag (u : Int) : mag (-u) = mag u := by
  unfold mag
  split <;> split <;> omega

theorem fixedCost (x y : Int) (u b : Bool) :
    (if b then x-y else x+y)*spin (if b then !u else u) =
    (if b then y-x else x+y)*spin u := by
  cases b <;> cases u <;> simp [spin] <;> omega

theorem proposed (x u a b c : Int) (w : Bool) :
    ((x+u*(a-b))+c)*spin w ≤ mag (x+u*(a-b)+c) := load _ _

theorem priceDifference (x y u a b c : Int) :
    x+u*(a-b)+y*(c-b) = x-(u+y)*b+u*a+y*c := by grind

theorem fixedDominated (x y : Int) (w : Bool) :
    (y-x)*spin w ≤ mag (x-y) := by
  have h : (y-x)*spin w ≤ mag (y-x) := load _ _
  rw [show y-x=-(x-y) by omega, reverseMag] at h
  rw [show y-x=-(x-y) by omega]
  exact h

theorem doubled (x y : Int) (h : x=2*y) : mag x = 2*mag y := by
  unfold mag
  split <;> split <;> omega

theorem listSupport {A : Type} (s : List A) (x : A → Int) (w : A → Bool) :
    total s (fun i => x i*spin (w i)) ≤ total s (fun i => mag (x i)) :=
  totalLE s _ _ (fun _ _ => load _ _)

theorem listShift {A : Type} (s : List A) (x y : A → Int) :
    total s (fun i => mag (x i+y i)) ≤ total s (fun i => mag (x i)) +
    total s (fun i => mag (y i)) := by
  rw [← addTotals]
  exact totalLE s _ _ (fun i _ => triangle _ _)

theorem scaleCost (u x : Int) : mag (u*x) = mag u * mag x := by
  by_cases a : u < 0
  · by_cases b : x < 0
    · have c := Int.mul_pos (show 0 < -u by omega) (show 0 < -x by omega)
      rw [Int.neg_mul_neg] at c
      simp [mag,a,b,show ¬ u*x<0 by omega,Int.neg_mul_neg]
    · have c := Int.mul_nonneg (show 0 ≤ -u by omega) (show 0 ≤ x by omega)
      rw [Int.neg_mul] at c
      simp [mag,a,b,Int.neg_mul]
      omega
  · by_cases b : x < 0
    · have c := Int.mul_nonneg (show 0 ≤ u by omega) (show 0 ≤ -x by omega)
      rw [Int.mul_neg] at c
      simp [mag,a,b,Int.mul_neg]
      omega
    · have c := Int.mul_nonneg (show 0 ≤ u by omega) (show 0 ≤ x by omega)
      simp [mag,a,b,show ¬ u*x<0 by omega]

theorem changeBound {A : Type} (s : List A) (u : Int) (x : A → Int) (w : A → Bool) :
    total s (fun i => u*x i*spin (w i)) ≤ mag u * total s (fun i => mag (x i)) := by
  rw [← mulTotal]
  apply totalLE
  intro i _
  rw [← scaleCost]
  exact load _ _

theorem twoPencils (a b s r : Int)
    (h : a ≤ s*r) (g : b ≤ s*r) : a+b ≤ 2*s*r := by
  rw [Int.mul_assoc]
  omega

theorem screenTerm (v u g a b p q l : Int) (hv : 0 ≤ v) (hu : 0 ≤ u)
    (hg : 1 ≤ g ∧ g ≤ 6)
    (ha : a ≤ p+2*g*l) (hb : b ≤ q+2*g*l) :
    60/g*(v*a+u*b) ≤ 60/g*(v*p+u*q)+120*(v+u)*l := by
  have h := Int.mul_le_mul_of_nonneg_left ha hv
  have k := Int.mul_le_mul_of_nonneg_left hb hu
  have t := commonUnit g hg
  have m := Int.mul_le_mul_of_nonneg_left (Int.add_le_add h k) (show 0≤60/g by omega)
  apply Int.le_trans m
  have w : 60/g*(v*(p+2*g*l)+u*(q+2*g*l)) =
      60/g*(v*p+u*q)+2*(60/g*g)*(v+u)*l := by grind
  rw [w,t.1]
  exact Int.le_refl _

theorem screenTest (x y p q u v l : Int)
    (a : x ≤ p+120*(v+u)*l) (b : y ≤ q+120*(v+u)*l)
    (c : p+q+240*(v+u)*l ≤ 0) : x+y ≤ 0 := by
  have : 240*(v+u)*l = 2*(120*(v+u)*l) := by grind
  omega

theorem lazyReplace (a b c d w x y z p : Int)
    (ha : a ≤ w) (hb : b ≤ x) (hc : c ≤ y) (hd : d ≤ z)
    (hp : p=w+x+y+z) :
    a+b+c+d ≤ p ∧ a+b+c+d ≤ p+(a-w) ∧ a+b+c+d ≤ p+(a-w)+(b-x) := by omega

theorem globalBalanced (k : Nat) (K : Nat → Nat → Int) (i j : Nat → Int)
    (s d u v : Nat × Nat → Nat → Int)
    (ri : total (List.range k) i = 0) (cj : total (List.range k) j = 0)
    (bound : ∀ m n, 0 < m → 0 < n → ∀ a b, valid (List.range k) i a →
       valid (List.range k) j b → adjusted k 490176000 i j m n K s d u v a b ≤ 0) :
    48 * grid (List.range k) (List.range k) K ≤ 14 * ((12*(k:Int))*(12*k)) := by
  have h := board k 490176000 K i j s d u v (by decide) ri cj bound
  have e : 14 * ((12*(k:Int))*(12*k)) = 48*(42*(k:Int)*k) := by grind
  omega

-- Closed score interval and projected cuts.

theorem scoreScale : 40*(12254400 : Int)=490176000 ∧
    160*(12254400 : Int)=4*490176000 := by decide

theorem compression (z u : Int) (h : z=6127200*u) :
    3063600*(2*u+4)=z+12254400 := by omega

theorem allowance (z w : Int) :
    -160*z≤4*490176000*w ↔ 0≤z+12254400*w := by omega

theorem rectangle (a b c d n : Int)
    (h : 0≤a+b+c+d+12254400*n) :
    -160*(a+b+c+d)≤4*490176000*n := by omega

theorem cornerCost (left w c b : Int) (h : w*c+left≤b) (j : 0≤left)
    (hw : 0<w) : c≤b/w := by
  rw [Int.le_ediv_iff_mul_le hw]
  rw [Int.mul_comm]
  omega

theorem lossAllowance (lb mx val slack other : Int)
    (a : val≤lb) (b : mx-val+other≤slack)
    (c : 0≤other) :
    0≤lb-val ∧ lb-val≤lb-(mx-slack) := by omega

theorem largeLoad (c w z : Int) (a : z=0 ∨ z=1) (h : w<c) (b : c*z≤w) :
    z=0 := by rcases a with rfl|rfl <;> simp_all <;> omega

theorem largeLink (c w x y : Int) (a : x=0 ∨ x=1) (b : y=0 ∨ y=1)
    (h : w<c) (cost : c*x*(1-y)≤w) : x≤y := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> simp_all <;> omega

theorem closedInterval (l w : Int) : 0≤w-l ↔ l≤w := by omega

theorem graphBound (x y e t h : Int)
    (event : e=0 ∨ e=1) (mark : t=0 ∨ t=1)
    (a : 0≤x) (b : y+1≤h) (path : t=0 → y+e≤x) :
    e≤x-y+h*t := by rcases mark with rfl|rfl <;> simp_all <;> omega

theorem sumBound {A : Type} (xs : List A) (x y e t : A → Int) (h : Int)
    (edges : ∀ a, e a≤x a-y a+h*t a) :
    total xs e ≤ total xs x-total xs y+h*total xs t := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    have := edges a
    simp only [total, List.map_cons, List.sum_cons] at *
    rw [Int.mul_add]
    omega

theorem zeroDrift {A : Type} (xs : List A) (x y e t : A → Int) (h : Int)
    (edges : ∀ a, e a≤x a-y a+h*t a) (equal : total xs x=total xs y) :
    total xs e≤h*total xs t := by
  have := sumBound xs x y e t h edges
  omega

theorem gapMark (g t : Rat) (a : 0≤g) (b : t=0 ∨ (t=1 ∧ 1<160*g)) :
    t≤160*g := by grind

theorem contactPotentials (i j i' j' e f m t : Int)
    (p : 0≤i) (q : 0≤j) (a : i'≤3) (b : j'≤3)
    (mark : t=0 ∨ t=1) (m1 : m≤1) (events : t=0 → m≤e+f)
    (l : t=0 → i'+e≤i) (r : t=0 → j'+f≤j) :
    m≤(i+j)-(i'+j')+7*t := by
  rcases mark with rfl|rfl <;> omega

theorem sq (x : Rat) : 0≤x*x := by
  by_cases h : 0≤x
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0≤ -x by grind) (show 0≤ -x by grind)
    grind

theorem contactLoss (q g t m : Rat) (a : t≤160*g) (b : g≤q) (c : m≤7*t) :
    m≤1120*q := by grind

theorem classMiss (x y e : Rat) (a : 0≤x) (a0 : 0≤y) (b : x≤e) (c : y≤e)
    (d : 4*e≤1) (loss : x+y-2*x*y≤e) :
    10*(e+x*y)≤11*e := by
  have p := Rat.mul_nonneg a (show 0≤1-4*y by grind)
  have := Rat.mul_nonneg a0 (show 0≤1-4*x by grind)
  have := Rat.mul_nonneg (show 0≤1-3*(x+y) by grind)
    (show 0≤x+y by grind)
  have := sq (x-y)
  grind

end Orientation
