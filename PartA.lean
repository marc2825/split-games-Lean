import Isolated

/-! The finite-candidate classification when 3 is allowed, S Theorem 1.1(a). -/
namespace Squares
open Audit.Greedy

/-- Membership in the set of thresholds A(K). -/
def Member (K : ℕ → Prop) (a : ℕ) :=
  ∃ g : Grid, g.a = a ∧ Audit.Greedy.W K a = g.Accept

/-- The three searches of Proposition 3.1, before checking admissibility. -/
noncomputable def firstP (K : ℕ → Prop) (a : ℕ) :=
  nextPoint K (Initial a) (2*a-1)
noncomputable def secondP (K : ℕ → Prop) (a : ℕ) :=
  nextPoint K (Block a (firstP K a)) (firstP K a)
noncomputable def candidateH (K : ℕ → Prop) (a : ℕ) := secondP K a + 1 - 2*a
noncomputable def candidateD (K : ℕ → Prop) (a : ℕ) := candidateH K a + (firstP K a - a)
noncomputable def candidateM (K : ℕ → Prop) (a : ℕ) :=
  nextPoint K (RowZero a (firstP K a) (secondP K a) (candidateD K a))
    (secondP K a + candidateD K a) - a

def Candidate (K : ℕ → Prop) (a : ℕ) (g : Grid) :=
  g.a = a ∧ g.m = candidateM K a ∧ g.d = candidateD K a ∧ g.h = candidateH K a

variable {K : ℕ → Prop} {a t : ℕ}

/-- The three searches terminate within explicit bounds for every threshold,
    before knowing whether the candidate is admissible or passes either test. -/
theorem searchBounds (cap : ∀ k, K k → k ≤ t) :
    let p := firstP K a
    let q := secondP K a
    let d := candidateD K a
    let r := nextPoint K (RowZero a p q d) (q+d)
    2*a-1 < p ∧ p ≤ (t+1)*(2*a-1)+1 ∧
    p < q ∧ q ≤ (t+1)*p+1 ∧ q+d < r ∧ r ≤ (t+1)*(q+d)+1 := by
  have b := nextBound (U:=Initial a) (b:=2*a-1) cap (fun _ w => w.2)
  change 2*a-1 < firstP K a ∧ _ at b
  have c := nextBound (U:=Block a (firstP K a)) (b:=firstP K a) cap
    (by intro n w; unfold Block Initial at w; omega)
  change firstP K a < secondP K a ∧ _ at c
  have f := nextBound (U:=RowZero a (firstP K a) (secondP K a) (candidateD K a))
    (b:=secondP K a + candidateD K a) cap
    (by intro n w; unfold RowZero Block Initial at w; omega)
  exact ⟨b.1,b.2.2,c.1,c.2.2,f.1,f.2.2⟩

/-- The recovered coefficients are forced by greedy equality. -/
theorem forced {g : Grid} (valid : ∀ k, K k → 2 ≤ k)
    (eq : Audit.Greedy.W K g.a = g.Accept) : Candidate K g.a g := by
  have ha := g.ha
  have law := canonical (by omega : 1 ≤ g.a) valid
  rw [eq] at law
  obtain ⟨_,u,v,w⟩ := g.recovery valid law
  have i : firstP K g.a = g.p := u
  have j : secondP K g.a = g.spot := by unfold secondP; rw [i,v]
  have h : g.h = candidateH K g.a := by
    unfold candidateH; rw [j]; unfold Grid.spot; omega
  have d : g.d = candidateD K g.a := by
    have := g.bounds
    unfold candidateD; rw [← h,i]; unfold Grid.p Grid.C at *; omega
  exact ⟨rfl,by unfold candidateM; rw [← d,j,i,w]; omega,d,h⟩

/-- Uniqueness of an admissible triple for fixed K and a, with or without 3. -/
theorem uniqueGrid {g f : Grid} (valid : ∀ k, K k → 2 ≤ k)
    (a0 : g.a = f.a) (e : Audit.Greedy.W K g.a = g.Accept)
    (d : Audit.Greedy.W K f.a = f.Accept) : g = f := by
  have u := forced valid e
  have v := forced valid d
  rw [a0] at u
  obtain ⟨_,r,s,t⟩ := u
  obtain ⟨_,p,q,z⟩ := v
  have same : g.m = f.m ∧ g.d = f.d ∧ g.h = f.h :=
    ⟨r.trans p.symm,s.trans q.symm,t.trans z.symm⟩
  cases g; cases f
  simp only [Grid.mk.injEq] at *
  exact ⟨a0,same⟩

/-- Part (a). The threshold must lie in the stated range, and membership
    is equivalent to admissibility and the two tests for the recovered triple.
    Any upper bound t works, in particular t = max K. -/
theorem classificationThree (valid : ∀ k, K k → 2 ≤ k)
    (cap : ∀ k, K k → k ≤ t) (three : K 3) :
    Member K a ↔ 2 ≤ a ∧ a ≤ (t-3)/2 ∧
      ∃ g : Grid, Candidate K a g ∧ (∀ k, K k → ¬ g.Within k) ∧ g.Covered K := by
  constructor
  · rintro ⟨g,rfl,eq⟩
    have ha := g.ha
    have law := canonical (by omega : 1 ≤ g.a) valid
    rw [eq] at law
    exact ⟨ha,g.threeBound valid law cap three,g,forced valid eq,(g.exactCriterion valid).mp eq⟩
  · rintro ⟨_,_,g,⟨rfl,_⟩,tests⟩
    exact ⟨g,rfl,(g.exactCriterion valid).mpr tests⟩

end Squares
