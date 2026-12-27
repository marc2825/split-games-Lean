import PartB
import PartA
import LeastPeriod
import Runs
import Thresholds

/-! Independent clients of the classification and the intermediate results
of Sections 2 to 6. The right-hand side of the main equivalence below uses
an explicit indicator and strict integer inequalities. -/
namespace PaperS
open Squares Audit Audit.Greedy Classical
variable {K : ℕ → Prop} {a t k n : ℕ} {m d i e : ℤ} {g : Grid}

/-- Quantify over three positive integers and the three displayed
inequalities. Equality of sets ranges over every natural number. -/
def Realizes (K : ℕ → Prop) (a : ℕ) :=
  2 ≤ a ∧ ∃ M D H : ℕ, 0 < M ∧ 0 < D ∧ 0 < H ∧
    (a:ℤ)-1+2 ≤ (D:ℤ)-H ∧ (D:ℤ)-H+2 ≤ H ∧
    2*((H:ℤ)+D+((a:ℤ)-1)) < M ∧
    ∀ x, Audit.Greedy.W K a x ↔ V a M D H x

/-- The grid record adds no hidden condition. -/
theorem membership : Realizes K a ↔ Member K a := by
  constructor
  · rintro ⟨ha,M,D,H,_,_,_,l,r,b,w⟩
    exact ⟨⟨a,M,D,H,ha,l,r,b⟩,rfl,funext fun x => propext (w x)⟩
  rintro ⟨z,rfl,h⟩
  have := z.ha
  have := z.left
  have := z.right
  have := z.large
  refine ⟨z.ha,z.m,z.d,z.h,by omega,by omega,by omega,z.left,z.right,z.large,?_⟩
  intro x
  rw [h]
  exact Iff.rfl

/-- Theorem 1.1(a). Use the original existential definition on the left
and test only the recovered parameters on the right. -/
theorem t11a (valid : ∀ j, K j → 2 ≤ j) (cap : ∀ j, K j → j ≤ t) (three : K 3) :
    Realizes K a ↔ 2 ≤ a ∧ 2*a+3 ≤ t ∧
    ∃ z : Grid, Candidate K a z ∧ (∀ j, K j → ¬z.Within j) ∧ z.Covered K := by
  have := cap 3 three
  rw [membership,classificationThree valid cap three]
  have h : a ≤ (t-3)/2 ↔ 2*a+3 ≤ t := by omega
  rw [h]

/-- The indicator of the predecessor of the shorter length is evaluated
in K, including at the first eligible length five. -/
noncomputable def chi (K : ℕ → Prop) (u : ℕ) : ℤ := if K (u-1) then 1 else 0

/-- The two tests with the multiplication order and signs of the paper. -/
def Tests (K : ℕ → Prop) (a : ℕ) (m d : ℤ) :=
  (∀ u v, Consecutive K u v → 5 ≤ u →
    (4*(u:ℤ)-6+2*chi K u-v)*a ≥ (u:ℤ)-1-chi K u) ∧
  ∀ j, K j → ((a:ℤ)-1)*B m d j < Squares.W m d j + Z m d j

/-- No positivity of the gap coefficient or of B is imposed. -/
theorem tests : Tests K a m d ↔ Checks K m d a := by
  constructor
  · rintro ⟨l,r⟩
    constructor
    · intro j v
      unfold Test
      rw [mul_comm]
      exact not_le.mpr (r j v)
    intro u v hu hv lo lt h c y no
    have z : c = chi K u := by
      unfold chi
      split
      · exact y (by assumption)
      · exact no (by assumption)
    rw [z]
    exact l u v ⟨hu,hv,lt,h⟩ lo
  rintro ⟨r,l⟩
  constructor
  · rintro u v ⟨hu,hv,lt,h⟩ lo
    exact l u v hu hv lo lt h (chi K u)
      (fun p => if_pos p) (fun p => if_neg p)
  intro j v
  rw [mul_comm]
  exact lt_of_not_ge (r j v)

/-- Theorem 1.1(b). Assume only the length domain, maximum, absence
of three, and threshold. In particular neither spacing nor coverage
nor a preselected branch is a hypothesis. -/
theorem t11b (valid : ∀ j, K j → 2 ≤ j) (no : ¬ K 3) (top : K t)
    (cap : ∀ j, K j → j ≤ t) (ha : 2 ≤ a) :
    Realizes K a ↔ 7 ≤ t ∧ K 2 ∧ K 4 ∧ K 5 ∧ ¬ K (t-1) ∧
      ∃ u v, ((u = 6 ∧ v = 0 ∧ ¬ K 7) ∨
        (u = 6 ∧ v = 1 ∧ K 7 ∧ ¬ K 6 ∧ ¬ K 8) ∨
        (u = 7 ∧ v = -1 ∧ K 7 ∧ (K 6 ∨ K 8))) ∧ Tests K a u v := by
  have f : Family K t := ⟨valid,no,top,cap⟩
  rw [membership,classificationNoThree f ha]
  constructor
  · rintro ⟨u,v,r,s⟩
    exact ⟨r.far,r.two,r.four,r.five,r.last,u,v,r.pick,tests.mpr s⟩
  rintro ⟨l,h2,h4,h5,hp,u,v,c,b⟩
  exact ⟨u,v,⟨f,h2,h4,h5,l,hp,c⟩,tests.mp b⟩

/-- Uniqueness in 1.1(b) ranges over every realizing grid, without a
condition on the competing grid's branch. -/
theorem unique (ha : 2 ≤ a) (r : Layout K t m d) (h : Tests K a m d) :
    let u := (4*(t:ℤ)-6)*a-((t:ℤ)-1)
    ∃ z : Grid, z.a = a ∧ (z.m:ℤ) = m*u+d*a+1 ∧
      (z.d:ℤ) = u+a ∧ (z.h:ℤ) = u-2*a+1 ∧ Audit.Greedy.W K a = z.Accept ∧
      ∀ y : Grid, y.a = a → Audit.Greedy.W K a = y.Accept → y = z := by
  obtain ⟨z,rfl,u,w,x⟩ := classificationUnique ha r (tests.mp h)
  exact ⟨z,rfl,u.em,u.ed,u.eh,w,x⟩

/-- Lemma 2.1. Count both linear and cyclic runs and all residues. -/
theorem l21 (eq : (n:ℤ) = g.a+i*g.m+e) (lo : 0 ≤ i) (hi : i ≤ g.L)
    (el : 0 ≤ e) (eu : e < g.m) (nu : n < g.a+g.P) :
    (g.Accept n ↔ g.Row i e) ∧
    Grid.Counted g.residues (2*(g.a:ℤ)^2) ∧
    Grid.Counted (g.Start false) (4*(g.a:ℤ)-2) ∧
    Grid.Counted (g.Start true) (4*(g.a:ℤ)-2) :=
  ⟨g.rowIff eq lo hi el eu nu,g.residueCount,g.runCount false,g.runCount true⟩

/-- Lemma 2.2. Any start of eventual periodicity is allowed. -/
theorem l22 (g : Grid) : g.Repeats g.P g.a ∧ 0 < g.P ∧
    ∀ p y, 1 ≤ p → g.a ≤ y → (∀ x, y ≤ x → (g.Accept x ↔ g.Accept (x+p))) → g.P ∣ p :=
  g.leastPeriod

/-- Lemma 2.3. Sums covering holes use actual accepted terms, not residues. -/
theorem l23 (g : Grid) (v : ∀ j, K j → 2 ≤ j) :
    Audit.Greedy.W K g.a = g.Accept ↔
    (∀ j, K j → ¬ ModCollision g.P (squareResidues g.a g.m g.d g.h) j) ∧
    ∀ x, g.a ≤ x → x < g.a+g.P → ¬g.Accept x → ∃ j, K j ∧ SumOf g.Accept j x :=
  twoSquareCriterion g.ha (by have := g.bounds; omega : 1 ≤ g.h) v

/-- Proposition 2.4. Include the floor bounds for arbitrary permitted rho. -/
theorem p24 (g : Grid) (hk : 1 ≤ k) {ρ : ℤ} (hr : 1 ≤ ρ)
    (rd : ρ*((g.d:ℤ)+2*g.a) ≤ g.m) (rh : ρ*g.h ≤ g.m) :
    (ModCollision g.P (squareResidues g.a g.m g.d g.h) k ↔
      ∃ r u v, Fits g.a g.m g.d g.h k r u v) ∧
    ∀ r u v, Fits g.a g.m g.d g.h k r u v →
      |u| ≤ (k:ℤ)+1+k/ρ ∧ |v| ≤ ((k:ℤ)+1+k/ρ+k)/ρ := by
  have := g.bounds
  have := g.ha
  have := g.left
  exact ⟨boxTest g.ha (by omega),fun _ _ _ w =>
    boxLimits (by omega) (by omega) (by omega) (by omega) hr rd rh w⟩

/-- Lemma 2.5. Equivalence for one length, including k = 1. -/
theorem l25 (hk : 1 ≤ k) (eq : (n:ℤ) = g.a+i*g.m+e) (hi : i ≤ g.L)
    (el : 0 ≤ e) (eu : e < g.m) (nu : n < g.a+g.P) :
    SumOf g.Accept k n ↔ g.Tag k i e := g.tagIff hk eq hi el eu nu

/-- A realizing grid satisfies the greedy recursion without an extra premise. -/
theorem law (v : ∀ j, K j → 2 ≤ j) (eq : Audit.Greedy.W K g.a = g.Accept) :
    Law K g.a g.Accept := by
  rw [← eq]
  exact canonical (le_trans (by decide : 1 ≤ 2) g.ha) v

/-- Proposition 3.1. Both the recovered triple and uniqueness are required. -/
theorem p31 (v : ∀ j, K j → 2 ≤ j) (eq : Audit.Greedy.W K g.a = g.Accept) :
    K 2 ∧ Candidate K g.a g ∧
      ∀ z : Grid, z.a = g.a → Audit.Greedy.W K g.a = z.Accept → z = g :=
  ⟨(g.recovery v (law v eq)).1,forced v eq,
    fun _ h r => uniqueGrid v h (by rwa [h]) eq⟩

/-- Proposition 3.2. Both cases are consequences of the same hypothesis. -/
theorem p32 (v : ∀ j, K j → 2 ≤ j) (cap : ∀ j, K j → j ≤ t)
    (eq : Audit.Greedy.W K g.a = g.Accept) :
    (K 3 → g.a ≤ (t-3)/2) ∧ (¬K 3 → g.p = 4*g.a-1 ∧ K 4) :=
  ⟨g.threeBound v (law v eq) cap,g.noThree v (law v eq)⟩

/-- Lemma 3.3. Include every fixed copy count and both excluded points. -/
theorem l33 (ha : 2 ≤ a) :
    (∀ j : ℤ, 0 ≤ j → j ≤ k →
      (Seam.Copies a k n j ↔ (k:ℤ)*a+j*(3*(a:ℤ)-1) ≤ n ∧
        (n:ℤ) ≤ k*(2*(a:ℤ)-1)+2*a*j)) ∧
    (3 ≤ k → Span (Seam.Reach a k) ((k:ℤ)*a) (G k a-1)) ∧
    (SumOf (Block a (4*a-1)) k n → (n:ℤ) ≠ G k a ∧ (n:ℤ) ≠ G k a+2*a+1) :=
  ⟨fun _ l u => Seam.copiesIff ha l u,fun h => Seam.main (by omega) (by omega),
    fun h => Seam.holes (by omega) ((Seam.reachIff ha).mp h)⟩

/-- Lemma 3.4 even without assuming length two separately. -/
theorem l34 (f : Family K t) (eq : Audit.Greedy.W K g.a = g.Accept) :
    (t:ℤ)*g.a ≤ g.spot := g.upper f (law f.valid eq)

/-- Proposition 3.5. Recover the displayed two alternatives before
using any exclusion of t minus one. -/
theorem p35 (f : Family K t) (eq : Audit.Greedy.W K g.a = g.Accept) :
    (g.spot:ℤ) = (if K (t-1) then G t g.a+2*g.a+1 else G t g.a) ∧ Gaps K g.a :=
  ⟨g.second f (law f.valid eq),g.necessaryGaps f (law f.valid eq)⟩

/-- Proposition 4.1 for an arbitrary realization. -/
theorem p41 (f : Family K t) (eq : Audit.Greedy.W K g.a = g.Accept) :
    ¬K (t-1) ∧ (g.spot:ℤ) = G t g.a ∧ K 5 ∧ 7 ≤ t := g.required f (law f.valid eq)

/-- Proposition 4.2. Construct the candidate using condition one only. -/
theorem p42 (ha : 2 ≤ a) (r : Layout K t m d) :
    ∃ z : Grid, z.a = a ∧ Model z t m d ∧
      ¬∃ j, K j ∧ SumOf (RowZero z.a z.p z.spot z.d) j (z.a+z.m) := by
  obtain ⟨z,s,e⟩ := modelExists r ha
  exact ⟨z,s,e,e.excludeM r⟩

/-- Proposition 5.1. Conditions one and two alone must cover each actual
hole. Include both endpoints in the stronger statement for the first row. -/
theorem p51 (ha : 2 ≤ a) (r : Layout K t m d) (gap : Gaps K a) :
    ∃ z : Grid, z.a = a ∧ Model z t m d ∧
    (∀ x, a ≤ x → x < a+z.P → ¬z.Accept x → ∃ j, K j ∧ SumOf z.Accept j x) ∧
    ∀ x, 2*z.spot+a+1 ≤ x → x ≤ a+z.m-1 →
      ∃ j, K j ∧ SumOf (RowZero a z.p z.spot z.d) j x := by
  obtain ⟨z,rfl,e⟩ := modelExists r ha
  obtain ⟨l,u⟩ := e.uniformCoverage r gap
  have := z.ha
  exact ⟨z,rfl,e,l,fun x lo hi => u x lo (by omega)⟩

/-- Proposition 6.1 for the original residue collision, not just a box.
The integer k need not itself belong to the length set. -/
theorem p61 (z : Model g t m d) (p : Branch m d) (ht : 7 ≤ t)
    (lo : 2 ≤ k) (hi : k ≤ t) :
    ModCollision g.P (squareResidues g.a g.m g.d g.h) k ↔
      k = t-1 ∨ ((g.a:ℤ)-1)*B m d k ≥ Squares.W m d k + Z m d k := by
  have ha := g.ha
  have hh : 1 ≤ g.h := by have := g.bounds; omega
  unfold Grid.P
  rw [branchBridge ha hh z.em z.ed z.eh,
    collisionCriterion p (by omega) (by omega) k (by omega) (by omega)]
  unfold Test
  rw [mul_comm (B m d k)]
  exact or_congr (by omega) Iff.rfl

end PaperS

#print axioms PaperS.membership
#print axioms PaperS.t11a
#print axioms PaperS.tests
#print axioms PaperS.t11b
#print axioms PaperS.unique
#print axioms PaperS.l21
#print axioms PaperS.l22
#print axioms PaperS.l23
#print axioms PaperS.p24
#print axioms PaperS.l25
#print axioms PaperS.law
#print axioms PaperS.p31
#print axioms PaperS.p32
#print axioms PaperS.l33
#print axioms PaperS.l34
#print axioms PaperS.p35
#print axioms PaperS.p41
#print axioms PaperS.p42
#print axioms PaperS.p51
#print axioms PaperS.p61
