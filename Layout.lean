import Required

/-! The three spacings and admissible model in Theorem 1.1(b). -/
namespace Squares

/-- Table 1 as a predicate retaining the tests on K. -/
def Choice (K : ℕ → Prop) (m d : ℤ) :=
  (m = 6 ∧ d = 0 ∧ ¬ K 7) ∨
  (m = 6 ∧ d = 1 ∧ K 7 ∧ ¬ K 6 ∧ ¬ K 8) ∨
  (m = 7 ∧ d = -1 ∧ K 7 ∧ (K 6 ∨ K 8))

/-- Condition 1 in the setting of Theorem 1.1(b). -/
structure Layout (K : ℕ → Prop) (t : ℕ) (m d : ℤ)  : Prop extends Family K t where
  two : K 2
  four : K 4
  five : K 5
  far : 7 ≤ t
  last : ¬ K (t-1)
  pick : Choice K m d

variable {K : ℕ → Prop} {t : ℕ} {m d a : ℤ}

/-- At least one branch of the table applies to any given length set. -/
theorem chooseBranch (K : ℕ → Prop) : ∃ m d, Choice K m d := by
  by_cases y : K 7
  · by_cases z : K 6 ∨ K 8
    · exact ⟨7,-1,.inr (.inr ⟨rfl,rfl,y,z⟩)⟩
    exact ⟨6,1,.inr (.inl ⟨rfl,rfl,y,fun v => z (.inl v),fun v => z (.inr v)⟩)⟩
  exact ⟨6,0,.inl ⟨rfl,rfl,y⟩⟩

/-- The membership tests defining the branches are mutually exclusive. -/
theorem uniqueBranch {u v : ℤ} (f : Choice K m d) (g : Choice K u v) :
    m = u ∧ d = v := by
  rcases f with ⟨rfl,rfl,b⟩|⟨rfl,rfl,b,c,e⟩|⟨rfl,rfl,b,z⟩ <;>
    rcases g with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h,i,j⟩|⟨rfl,rfl,h,w⟩ <;> first
    | exact ⟨rfl,rfl⟩
    | contradiction
    | rcases z with _|_ <;> contradiction
    | rcases w with _|_ <;> contradiction

/-- The numerical parameters and bounds shared by all three spacings. -/
theorem Choice.numbers (p : Choice K m d) :
    Branch m d ∧ 6 ≤ m ∧ m ≤ 7 ∧ 6 ≤ m+d ∧ m+d ≤ 7 := by
  rcases p with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> unfold Branch <;> omega

/-- A membership witness determines condition 1. -/
theorem Grid.layout (g : Grid) (f : Family K t) (law : Audit.Greedy.Law K g.a g.Accept)
    (p : Choice K m d) : Layout K t m d := by
  obtain ⟨no,_,five,far⟩ := g.required f law
  exact ⟨f,(g.recovery f.valid law).1,(g.noThree f.valid law f.three).2,five,far,no,p⟩

/-- Lower bounds for g and the proposed spacing. -/
theorem Layout.sizes (r : Layout K t m d) (ha : 2 ≤ a) :
    19*a ≤ G t a ∧ 4*G t a < M m d t a := by
  have ht := r.far
  have w := mul_le_mul_of_nonneg_right (show 7 ≤ (t:ℤ) by omega) (show 0 ≤ 4*a-1 by omega)
  have l : 19*a ≤ G t a := by rw [Seam.formula]; linarith only [w,ha]
  refine ⟨l,?_⟩
  unfold M
  rcases r.pick with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> omega

/-- The three coefficients prescribed by (1.7), written without truncation. -/
structure Model (g : Grid) (t : ℕ) (m d : ℤ) : Prop where
  em : (g.m:ℤ) = M m d t g.a
  ed : (g.d:ℤ) = D t g.a
  eh : (g.h:ℤ) = H t g.a

/-- All three candidates are admissible before any collision test. -/
theorem modelExists {a : ℕ} (r : Layout K t m d) (ha : 2 ≤ a) :
    ∃ g : Grid, g.a = a ∧ Model g t m d := by
  obtain ⟨lo,hi⟩ := r.sizes (by omega : 2 ≤ (a:ℤ))
  let x := M m d t a
  let y := D t a
  let z := H t a
  have xx : (x.toNat:ℤ) = M m d t a := by unfold x; omega
  have yy : (y.toNat:ℤ) = D t a := by unfold y D; omega
  have zz : (z.toNat:ℤ) = H t a := by unfold z H; omega
  refine ⟨⟨a,x.toNat,y.toNat,z.toNat,ha,?_,?_,?_⟩,rfl,⟨xx,yy,zz⟩⟩ <;>
    unfold D at yy <;> unfold H at zz <;> omega

/-- Coordinates in the first row of a candidate model. -/
theorem Model.row {g : Grid} (e : Model g t m d) :
    (g.spot:ℤ) = G t g.a ∧ g.p = 4*g.a-1 ∧ g.d = g.spot+g.a ∧
    g.C = 3*(g.a:ℤ)-1 ∧ g.L = (g.a:ℤ)-1 := by
  have := g.ha
  obtain ⟨_,d0,h0⟩ := e
  unfold D at d0
  unfold H at h0
  unfold Grid.spot Grid.p Grid.C Grid.L; omega

end Squares
