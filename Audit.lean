import Mathlib.Data.Nat.Find

/- Ordered nonnegative parts. A predicate on the parts represents an arbitrary
   set of allowed summands. No use of modular residues in this definition. -/
namespace Audit
def SumOf (P : Nat → Prop) : Nat → Nat → Prop
  | 0, n => n = 0
  | k+1, n => ∃ y z, n = y + z ∧ P y ∧ SumOf P k z

/-- Replace the condition on each summand, using only implications below the total. -/
theorem monoSum {P Q : Nat → Prop} {k n : Nat} (s : SumOf P k n)
    (h : ∀ y, y ≤ n → P y → Q y) : SumOf Q k n := by
  induction k generalizing n with
  | zero => exact s
  | succ k ih =>
    obtain ⟨y,z,rfl,hy,hz⟩ := s
    exact ⟨y,z,rfl,h y (by omega) hy,ih hz fun i hi => h i (by omega)⟩

/-- Every integer between k times the endpoints is a sum of k interval elements. -/
theorem interval {P : Nat → Prop} {l u : Nat} (h : ∀ i, l ≤ i → i ≤ u → P i)
    (k n : Nat) (a : k*l ≤ n) (b : n ≤ k*u) : SumOf P k n := by
  induction k generalizing n with
  | zero => simp [SumOf] at b ⊢; omega
  | succ k ih =>
    rw [Nat.succ_mul] at a b
    have lu : l ≤ u := by
      apply Classical.byContradiction; intro hn
      have := Nat.mul_le_mul_left k (show u ≤ l by omega)
      omega
    have := Nat.mul_le_mul_left k lu
    let y := max l (n-k*u)
    refine ⟨y,n-y,by unfold y; omega, h y (by unfold y; omega) (by unfold y; omega), ?_⟩
    apply ih <;> unfold y <;> omega

/-- Bounds on each admissible part bound the sum. -/
theorem sumBounds {P : Nat → Prop} {k n l u : Nat} (s : SumOf P k n)
    (h : ∀ i, i ≤ n → P i → l ≤ i ∧ i ≤ u) : k*l ≤ n ∧ n ≤ k*u := by
  induction k generalizing n with
  | zero => simp [SumOf] at s; simp [s]
  | succ k ih =>
    obtain ⟨y,z,rfl,hy,hz⟩ := s
    have := h y (by omega) hy
    have := ih hz (fun i hi => h i (by omega))
    rw [Nat.succ_mul, Nat.succ_mul]
    omega

/-- A single admissible part can be padded with zeros to reach the arity. -/
theorem pad {P : Nat → Prop} {k n : Nat} (h0 : P 0) (hn : P n) (hk : 1 ≤ k) :
    SumOf P k n := by
  cases k with
  | zero => omega
  | succ k =>
    exact ⟨n,0,by omega,hn,interval (l:=0) (u:=0) (by intros; simp_all) k 0 (by simp) (by simp)⟩

/-- The minima are given with witnesses to make the result independent of any
    particular finite set implementation. Every legal finite nonempty rule
    set has these witnesses. No upper bound on costs or arities is used. -/
structure Game where
  rule : Nat → Nat → Prop
  A : Nat
  s : Nat
  d : Nat
  D : Nat
  valid : ∀ k c, rule k c → 2 ≤ k ∧ 1 ≤ c ∧ s ≤ c ∧ D ≤ k*A+c
  least : rule d s
  first : ∀ k, rule k s → d ≤ k
  play : s ≤ A
  attains : ∃ k c, rule k c ∧ D = k*A+c

namespace Game
variable (g : Game)

def Hit (P : Nat → Prop) (x : Nat) := ∃ k c n, g.rule k c ∧ x = c+n ∧ SumOf P k n
def Miss (E : Nat → Nat) (x v : Nat) := g.Hit (fun y => E y ≠ v) x

/-- The defining mex law, exactly (2.2). -/
structure IsE (E : Nat → Nat) : Prop where
  terminal : ∀ x, x < g.A → E x = 0
  missing : ∀ x, g.A ≤ x → g.Miss E x (E x)
  lower : ∀ x, g.A ≤ x → ∀ v, v < E x → ¬ g.Miss E x v

/-- Elementary inequalities between the cutoff, the minima and the first forbidden sum. -/
theorem basic : 0 < g.s ∧ g.s ≤ g.A ∧ 2 ≤ g.d ∧ g.A < g.D ∧ g.D ≤ g.d*g.A+g.s := by
  obtain ⟨k,c,h,r⟩ := g.attains
  have := g.valid k c h
  have := g.valid _ _ g.least
  have := g.play
  have := Nat.mul_le_mul_right g.A (show 1 ≤ k by omega)
  rw [Nat.one_mul] at this
  omega

/-- The cheapest rule gives a split with at most two distinct part values. -/
theorem smallMiss (E : Nat → Nat) (x : Nat) (hx : g.A ≤ x)
    (v : Nat) (h : E 0 ≠ v) (j : E (x-g.s) ≠ v) : g.Miss E x v := by
  have := g.basic
  exact ⟨_,_,x-g.s,g.least,by omega,pad (P:=fun y => E y ≠ v) h j (by omega)⟩


/-- Only values at strictly smaller heaps enter the mex test. -/
theorem transfer {g : Game} {x v : Nat} {F G : Nat → Nat}
    (eq : ∀ y, y < x → F y = G y) (h : g.Miss F x v) : g.Miss G x v := by
  obtain ⟨k,c,n,r,f,q⟩ := h
  have := g.valid _ _ r
  refine ⟨_,_,_,r,f,monoSum q ?_⟩
  intro i hi p
  rw [← eq i (by omega)]
  exact p

open Classical in
noncomputable def value (g : Game) (x : Nat) : Nat :=
  if hx : g.A ≤ x then
    let F := fun y => if _h : y < x then value g y else 0
    Nat.find (show ∃ v, g.Miss F x v from
      ⟨F 0 + F (x-g.s) + 1,g.smallMiss F x hx _ (by omega) (by omega)⟩)
  else 0
termination_by x

/-- The well-founded recursion realizes the terminal and mex laws. -/
theorem canonical (g : Game) : g.IsE g.value := by
  classical
  constructor
  · intro x hx
    rw [value, dif_neg (by omega : ¬g.A ≤ x)]
  · intro x hx
    rw [value, dif_pos hx]
    let F := fun y => if _h : y < x then g.value y else 0
    have h : ∃ v, g.Miss F x v :=
      ⟨F 0 + F (x-g.s) + 1,g.smallMiss F x hx _ (by omega) (by omega)⟩
    exact transfer (F:=F) (by intro i hi; simp [F,hi]) (Nat.find_spec h)
  · intro x hx v hv hh
    rw [value, dif_pos hx] at hv
    let F := fun y => if _h : y < x then g.value y else 0
    have h : ∃ j, g.Miss F x j :=
      ⟨F 0 + F (x-g.s) + 1,g.smallMiss F x hx _ (by omega) (by omega)⟩
    exact Nat.not_lt_of_ge (Nat.find_min' h
      (transfer (G:=F) (by intro i hi; simp [F,hi]) hh)) hv

/-- Any two solutions of the mex recurrence agree at every heap. -/
theorem unique {g : Game} {E F : Nat → Nat} (e : g.IsE E) (f : g.IsE F) : E = F := by
  funext x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases a : g.A ≤ x
    · rcases Nat.lt_trichotomy (E x) (F x) with h|h|h
      · exact False.elim (f.lower x a _ h (transfer ih (e.missing x a)))
      · exact h
      · exact False.elim (e.lower x a _ h (transfer (fun y hy => (ih y hy).symm) (f.missing x a)))
    · rw [e.terminal x (by omega), f.terminal x (by omega)]

variable {g} {E : Nat → Nat} (e : g.IsE E)
include e
/-- Positive values satisfy the greedy exclusion equation. -/
theorem support (x : Nat) :
    E x ≠ 0 ↔ g.A ≤ x ∧ ¬g.Hit (fun y => E y ≠ 0) x := by
  constructor
  · intro p
    have a : g.A ≤ x := Nat.le_of_not_gt (fun hx => p (e.terminal x hx))
    exact ⟨a,e.lower x a 0 (by omega)⟩
  · rintro ⟨a,p⟩ q
    have h := e.missing x a
    rw [q] at h
    exact p h

/-- The nim-value never exceeds two. -/
theorem threeValues (x : Nat) : E x ≤ 2 := by
  have := g.basic
  by_cases a : g.A ≤ x
  · have h0 := e.terminal 0 (by omega)
    apply Classical.byContradiction; intro h
    by_cases u : E (x-g.s) = 1
    · exact e.lower x a 2 (by omega) (g.smallMiss E x a 2 (by omega) (by omega))
    · exact e.lower x a 1 (by omega) (g.smallMiss E x a 1 (by omega) u)
  · have := e.terminal x (by omega); omega

/-- The entire initial interval from A through D minus one is positive. -/
theorem initial {x : Nat} (a : g.A ≤ x) (b : x < g.D) : E x ≠ 0 := by
  apply (support e x).2
  refine ⟨a, ?_⟩
  rintro ⟨k,c,n,r,h,s⟩
  have := g.valid k c r
  have := sumBounds (l:=g.A) (u:=n) s (fun i hi p =>
    ⟨(support e i).1 p |>.1,hi⟩)
  omega

/-- At and above D there is a split avoiding one, so the value is at most one. -/
theorem tail (x : Nat) (a : g.D ≤ x) : E x ≤ 1 := by
  obtain ⟨k,c,r,eq⟩ := g.attains
  have hr := g.valid k c r
  have h := g.basic
  have block : ∀ z, g.D ≤ z → z ≤ c+k*(g.D-1) → E z = 0 := by
    intro z lo hi
    apply Classical.byContradiction; intro hn
    apply ((support e z).1 hn).2
    exact ⟨k,c,z-c,r,by omega,interval (l:=g.A) (u:=g.D-1)
      (fun _ p q => initial e p (by omega)) _ _ (by omega) (by omega)⟩
  by_cases b : x ≤ c+k*(g.D-1)
  · have := block x a b; omega
  have h2 := Nat.mul_le_mul_right (g.D-1) hr.1
  rw [Nat.two_mul] at h2
  let U := g.D-g.A
  let z := x-c-(g.D+U)
  have hu : g.D + U ≤ k*(g.D-1)+1 := by unfold U; omega
  have ex : x = c + (g.D+U+z) := by unfold z; omega
  have alt : E z = 0 ∨ E (z+U) = 0 := by
    by_cases p : E z = 0
    · exact Or.inl p
    right
    apply Classical.byContradiction; intro q
    apply ((support e _).1 q).2
    have id : k*g.A = (k-1)*g.A + g.A := by
      exact (congrArg (fun t => t*g.A) (show k = k-1+1 by omega)).trans (Nat.succ_mul _ _)
    refine ⟨k,c,z+(k-1)*g.A,r,by unfold U; omega,?_⟩
    have sm := interval (P:=fun y => E y ≠ 0) (l:=g.A) (u:=g.A)
      (fun i i1 i2 => initial e i1 (by omega)) (k-1) ((k-1)*g.A) (by omega) (by omega)
    conv => arg 2; rw [show k = k-1+1 by omega]
    exact ⟨z,_,rfl,p,sm⟩
  have usePair : ∀ y w, x = c+(y+w) → E y = 0 → E w = 0 → E x ≤ 1 := by
    intro y w hh yy ww
    apply Classical.byContradiction; intro hn
    apply e.lower x (by omega) 1 (by omega)
    refine ⟨k,c,y+w,r,hh,?_⟩
    rw [show k = k-1+1 by omega]
    have := e.terminal 0 (by omega)
    exact ⟨y,w,rfl,by omega,pad (P:=fun i => E i ≠ 1) (by omega) (by omega) (by omega)⟩
  rcases alt with zz|zz
  · exact usePair (g.D+U) z ex (block _ (by omega) (by omega)) zz
  · exact usePair g.D (z+U) (by omega) (block _ (by omega) (by omega)) zz

/-- Candidate exceptional heaps are precisely those without an all-terminal split in the first block. -/
def T (g : Game) (x : Nat) : Prop :=
  g.A ≤ x ∧ x < g.D ∧ ¬ ∃ k c, g.rule k c ∧ c ≤ x ∧ x ≤ c+k*(g.A-1)

/-- Value two excludes an all-terminal split and must occur before D. -/
theorem memT {x : Nat} (p : E x = 2) : g.T x := by
  have a := ((support e x).1 (by omega)).1
  refine ⟨a, Nat.lt_of_not_ge (fun h => ?_), ?_⟩
  · have := tail e x h; omega
  rintro ⟨k,c,r,lo,hi⟩
  have := g.basic
  apply e.lower x a 1 (by omega)
  refine ⟨k,c,x-c,r,by omega,interval (l:=0) (u:=g.A-1) ?_ k _ (by simp) (by omega)⟩
  intro i _ ii
  have := e.terminal i (by omega)
  omega

/-- A candidate heap has value two when no split can reach an earlier two. -/
theorem early {x : Nat} (p : g.T x) (h : ∀ i, i+g.s ≤ x → E i ≠ 2) : E x = 2 := by
  have := threeValues e x
  have := initial e p.1 p.2.1
  by_contra hx
  have hm := e.missing x p.1
  rw [show E x = 1 by omega] at hm
  obtain ⟨k,c,n,r,rfl,q⟩ := hm
  have := g.valid _ _ r
  apply p.2.2
  refine ⟨k,c,r,by omega,?_⟩
  have b := sumBounds (l:=0) (u:=g.A-1) q (by
    intro i hi hh
    have := threeValues e i
    have := h i (by omega)
    have lt : i < g.D := by have := p.2.1; omega
    by_cases ai : g.A ≤ i
    · have := initial e ai lt; omega
    · omega)
  omega

omit e in
/-- The smallest-cost rule constrains the diameter of T to at most d minus two. -/
theorem diameter {u x : Nat} (a : g.T u) (b : g.T x) : x+2 ≤ u+g.d := by
  have := g.basic
  have := a.1
  have := b.2.1
  have hi : g.s+g.d*(g.A-1) < u :=
    Nat.lt_of_not_ge (fun hh => a.2.2 ⟨_,_,g.least,by omega,hh⟩)
  have id : g.d*g.A = g.d*(g.A-1)+g.d := by
    conv => lhs; rw [show g.A = g.A-1+1 by omega, Nat.mul_succ]
  omega

/-- The cost bound for physical rules makes every candidate exceptional. -/
theorem physical (s : g.d-1 ≤ g.s) (x : Nat) : E x = 2 ↔ g.T x := by
  refine ⟨memT e,fun p => early e p ?_⟩
  intro i hi h
  have := diameter (memT e h) p
  omega

variable {u : Nat} (tu : g.T u) (mi : ∀ i, g.T i → u ≤ i)
include tu mi

/-- The least candidate has value two. -/
theorem firstTwo : E u = 2 := by
  apply early e tu
  intro i hi h
  have := g.basic
  have := mi i (memT e h)
  omega

/-- For A at least two, exactly the first s positions in T's ambient interval can contribute, starting at its minimum. -/
theorem largeA (a : 2 ≤ g.A) (x : Nat) :
    E x = 2 ↔ g.T x ∧ u ≤ x ∧ x < u+g.s := by
  have := g.basic
  constructor
  · intro p
    have ht := memT e p
    refine ⟨ht,mi _ ht,?_⟩
    by_contra hx
    have := diameter tu ht
    have bd := Nat.mul_le_mul_left (g.d-1) (show 1 ≤ g.A-1 by omega)
    rw [Nat.mul_one] at bd
    apply e.lower x ht.1 1 (by omega)
    refine ⟨_,_,u+(x-u-g.s),g.least,by omega,?_⟩
    rw [show g.d = g.d-1+1 by omega]
    have := firstTwo e tu mi
    refine ⟨u,_,rfl,by omega,interval (l:=0) (u:=g.A-1) ?_ _ _ (by simp) (by omega)⟩
    intro i _ ii
    have := e.terminal i (by omega); omega
  · rintro ⟨p,_,q⟩
    apply early e p
    intro i hi h
    have := mi _ (memT e h)
    omega

omit tu mi e in
/-- Realize a multiple using repeated equal parts and zeros. -/
theorem copies {P : Nat → Prop} (h0 : P 0) (hu : P u) {k j : Nat} (h : j ≤ k) :
    SumOf P k (u*j) := by
  induction k generalizing j with
  | zero => simp [SumOf,show j = 0 by omega]
  | succ k ih =>
    cases j with
    | zero => simp only [Nat.mul_zero]; exact pad h0 h0 (by omega)
    | succ j =>
      rw [Nat.mul_succ,Nat.add_comm (u*j)]
      exact ⟨_,_,rfl,hu,ih (by omega)⟩

omit tu mi e in
/-- A sum of multiples is divisible by the common divisor. -/
theorem divisible {k n : Nat} (s : SumOf (fun i => u ∣ i) k n) : u ∣ n := by
  induction k generalizing n with
  | zero => simp [SumOf] at s; simp [s]
  | succ k ih =>
    obtain ⟨y,z,rfl,h,hs⟩ := s
    exact Nat.dvd_add h (ih hs)

/-- At unit threshold, a multiple of the first two remaining after a payment precludes value two. -/
theorem noRemainder (a : g.A = 1) {x : Nat} (p : E x = 2) {k c n : Nat}
    (r : g.rule k c) (f : x = c+n) (h : u ∣ n) : False := by
  obtain ⟨j,rfl⟩ := h
  have v := g.valid _ _ r
  rw [a,Nat.mul_one] at v
  have := tu.1
  have := firstTwo e tu mi
  have := e.terminal 0 (by omega)
  have hx := memT e p
  have := hx.2.1
  have h1 := Nat.mul_le_mul_right j (show 1 ≤ u by omega)
  rw [Nat.one_mul] at h1
  exact e.lower x hx.1 1 (by omega)
    ⟨_,_,_,r,f,copies (P:=fun i => E i ≠ 1) (u:=u) (by omega) (by omega) (by omega)⟩

/-- Every exception at unit threshold is a multiple of the first exception. -/
theorem twoMultiple (a : g.A = 1) {x : Nat} (p : E x = 2) : u ∣ x := by
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hn
  have := tu.1
  have := tu.2.1
  have := Nat.mod_lt x (show u > 0 by omega)
  apply absurd (show u ≤ x % u from mi _ ⟨by omega,by omega,?_⟩) (by omega)
  rintro ⟨k,c,r,h,b⟩
  simp [a] at b
  apply noRemainder e tu mi a p r (n:=u*(x/u)) _ ⟨x/u,rfl⟩
  rw [show c = x % u by omega, Nat.mod_add_div]

/-- At unit threshold the exceptions stop at D or the first divisible cost. -/
theorem unitA (a : g.A = 1) (x : Nat) :
    E x = 2 ↔ 0 < x ∧ x < g.D ∧ u ∣ x ∧ ¬ ∃ k c, g.rule k c ∧ u ∣ c ∧ c ≤ x := by
  constructor
  · intro p
    have := (memT e p).1
    have dx := twoMultiple e tu mi a p
    refine ⟨by omega,(memT e p).2.1,dx,?_⟩
    rintro ⟨k,c,r,dc,hc⟩
    have eq : x = c+(x-c) := by omega
    exact noRemainder e tu mi a p r eq ((Nat.dvd_add_iff_right dc).2 (eq ▸ dx))
  · rintro ⟨hx,b,dx,h⟩
    have := initial e (by omega : g.A ≤ x) b
    have := threeValues e x
    by_contra hn
    have hm := e.missing x (by omega)
    rw [show E x = 1 by omega] at hm
    obtain ⟨k,c,n,r,f,q⟩ := hm
    have := g.valid _ _ r
    have dn : u ∣ n := by
      apply divisible (k:=k)
      apply monoSum q
      intro i hi hh
      by_cases pos : 0 < i
      · have := initial e (by omega : g.A ≤ i) (by omega)
        have := threeValues e i
        exact twoMultiple e tu mi a (by omega)
      · simp [show i = 0 by omega]
    rw [f] at dx
    exact h ⟨_,_,r,(Nat.dvd_add_iff_left dn).2 dx,by omega⟩
omit tu mi e

/-- The greedy recurrence for W, including the lower cutoff. -/
def Greedy (g : Game) (W : Nat → Prop) :=
  ∀ x, W x ↔ g.A ≤ x ∧ ¬g.Hit W x

/-- Positive costs determine a unique solution of the greedy support equation. -/
theorem greedyUnique {g : Game} {W V : Nat → Prop} (h : g.Greedy W) (j : g.Greedy V) :
    W = V := by
  funext x
  apply propext
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [h x,j x]
    have eq : g.Hit W x ↔ g.Hit V x := by
      constructor
      · rintro ⟨k,c,n,r,f,s⟩
        have := g.valid _ _ r
        exact ⟨k,c,n,r,f,monoSum s (fun i hi => (ih i (by omega)).1)⟩
      · rintro ⟨k,c,n,r,f,s⟩
        have := g.valid _ _ r
        exact ⟨k,c,n,r,f,monoSum s (fun i hi => (ih i (by omega)).2)⟩
    rw [eq]

/-- The two lines of the exceptional set formula. The existential quantifier
    handles the empty case and the forbidden-cost predicate includes infinity. -/
def exceptional (g : Game) (x : Nat) :=
  ∃ u, g.T u ∧ (∀ i, g.T i → u ≤ i) ∧
    if 2 ≤ g.A then g.T x ∧ u ≤ x ∧ x < u+g.s
    else 0 < x ∧ x < g.D ∧ u ∣ x ∧ ¬ ∃ k c, g.rule k c ∧ u ∣ c ∧ c ≤ x

/-- Identify the exceptions without assuming that T is nonempty. -/
theorem exceptionFormula (g : Game) (x : Nat) : g.value x = 2 ↔ g.exceptional x := by
  classical
  have e := g.canonical
  have := g.basic
  have aux : ∀ u, g.T u → (∀ i, g.T i → u ≤ i) →
      (g.value x = 2 ↔ if 2 ≤ g.A then g.T x ∧ u ≤ x ∧ x < u+g.s
      else 0 < x ∧ x < g.D ∧ u ∣ x ∧ ¬ ∃ k c, g.rule k c ∧ u ∣ c ∧ c ≤ x) := by
    intro u p h
    split
    · exact largeA e p h (by omega) x
    · exact unitA e p h (by omega) x
  constructor
  · intro p
    have nonempty : ∃ i, g.T i := ⟨x,memT e p⟩
    have lo : ∀ i, g.T i → Nat.find nonempty ≤ i := fun _ => Nat.find_min' nonempty
    exact ⟨_,Nat.find_spec nonempty,lo,(aux _ (Nat.find_spec nonempty) lo).1 p⟩
  · rintro ⟨u,p,h,j⟩
    exact (aux u p h).2 j

open Classical in
/-- Theorem 3.1. The canonical value is the sum of the support and exception indicators. -/
theorem threeValueTheorem (g : Game) :
    ∃ W, g.Greedy W ∧ ∀ x, g.value x ≤ 2 ∧ (g.D ≤ x → g.value x ≤ 1) ∧
    (g.value x = 2 → g.T x) ∧
    g.value x = (if W x then 1 else 0) + (if g.exceptional x then 1 else 0) := by
  have e := g.canonical
  refine ⟨fun x => g.value x ≠ 0,support e,fun x =>
    ⟨threeValues e x,tail e x,memT e,?_⟩⟩
  have := threeValues e x
  rcases (show g.value x = 0 ∨ g.value x = 1 ∨ g.value x = 2 by omega) with h|h|h <;>
    simp [← exceptionFormula,h]

end Game
end Audit
