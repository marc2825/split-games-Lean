import Greedy

/-! S, Lemma 2.3. Only the residue description is needed here.
    The result does not require the geometric separation inequalities. -/
namespace Audit.Greedy
variable {a P k n : ℕ} {K R : ℕ → Prop}

/-- A set cut off below a threshold and periodic thereafter. -/
def Periodic (a P : ℕ) (R : ℕ → Prop) (x : ℕ) := a ≤ x ∧ R (x%P)

/-- A sum of k canonical residues lands on another allowed residue. -/
def ModCollision (P : ℕ) (R : ℕ → Prop) (k : ℕ) :=
  ∃ y, SumOf (fun i => i < P ∧ R i) k y ∧ R (y%P)

/-- Every hole in the first period is an actual sum, with no reduction. -/
def FirstCoverage (K : ℕ → Prop) (a P : ℕ) (R : ℕ → Prop) :=
  ∀ n, a ≤ n → n < a+P → ¬ Periodic a P R n → Excluded K (Periodic a P R) n

/-- Reducing a list of accepted integers preserves its total modulo P. -/
theorem reducePeriod (hp : 0 < P) (w : SumOf (Periodic a P R) k n) :
    ∃ y, SumOf (fun i => i < P ∧ R i) k y ∧ y%P = n%P := by
  induction k generalizing n with
  | zero => simp [SumOf] at w; exact ⟨0,rfl,by rw [w]⟩
  | succ k ih =>
    obtain ⟨i,j,rfl,hi,hj⟩ := w
    obtain ⟨y,sy,e⟩ := ih hj
    refine ⟨_,⟨i%P,y,rfl,⟨Nat.mod_lt _ hp,hi.2⟩,sy⟩,?_⟩
    rw [Nat.mod_add_mod,Nat.add_mod i y,e,← Nat.add_mod]

/-- A modular collision lifts to an actual sum in the thresholded set.
    A uniform shift by aP suffices for all summands. -/
theorem liftPeriod (hp : 0 < P) (hk : 1 ≤ k) (hit : ModCollision P R k) (a : ℕ) :
    ∃ n, Periodic a P R n ∧ SumOf (Periodic a P R) k n := by
  obtain ⟨y,sy,v⟩ := hit
  have l : a ≤ a*P := by simpa using Nat.mul_le_mul_left a hp
  have d : a*P ≤ k*(a*P) := by simpa using Nat.mul_le_mul_right (a*P) hk
  refine ⟨y+k*(a*P),⟨by omega,?_⟩,?_⟩
  · rwa [← Nat.mul_assoc,Nat.add_mul_mod_self_right]
  · apply monoSum ((shiftIff (m:=a*P)).mpr ⟨y,sy,rfl⟩)
    rintro i _ ⟨j,⟨u,r⟩,rfl⟩
    exact ⟨by omega,by rwa [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt u]⟩

/-- Periodic criterion for any residue set. Repetitions are allowed. -/
theorem periodicCriterion (ha : 1 ≤ a) (hp : 0 < P) (valid : ∀ k, K k → 2 ≤ k) :
    W K a = Periodic a P R ↔
      (∀ k, K k → ¬ ModCollision P R k) ∧ FirstCoverage K a P R := by
  constructor
  · intro eq
    have law := canonical ha valid
    rw [eq] at law
    constructor
    · intro k w hit
      obtain ⟨x,hx,s⟩ := liftPeriod hp (Nat.le_trans (by decide : 1 ≤ 2) (valid _ w)) hit a
      exact ((law x).mp hx).2 ⟨k,w,s⟩
    · intro x l _ hole
      by_contra hn
      exact hole ((law x).mpr ⟨l,hn⟩)
  · rintro ⟨clean,cover⟩
    apply unique ha valid
    intro x
    constructor
    · rintro ⟨l,v⟩
      refine ⟨l,?_⟩
      rintro ⟨k,w,si⟩
      obtain ⟨y,sy,e⟩ := reducePeriod hp si
      exact clean k w ⟨y,sy,by rwa [e]⟩
    · rintro ⟨l,no⟩
      by_contra hole
      let y := a+(x-a)%P
      let t := (x-a)/P
      have e : x = y+P*t := by
        have := Nat.mod_add_div (x-a) P
        unfold y t; omega
      have h : ¬ Periodic a P R y := by
        intro v
        apply hole
        exact ⟨l,by rw [e,Nat.add_mul_mod_self_left]; exact v.2⟩
      have low : a ≤ y := Nat.le_add_right _ _
      have up : y < a+P := Nat.add_lt_add_left (Nat.mod_lt _ hp) _
      obtain ⟨k,w,si⟩ := cover y low up h
      have := valid _ w
      apply no
      rw [e]
      refine ⟨k,w,shiftSum (by omega) si ?_⟩
      intro i hi
      exact ⟨Nat.le_trans hi.1 (Nat.le_add_right _ _),by rw [Nat.add_mul_mod_self_left]; exact hi.2⟩

end Audit.Greedy

namespace Squares
open Audit.Greedy

/-- Period of the two-square model. -/
def period (a m h : ℕ) := (a-1)*m+h

/-- Canonical residues of both lattice squares. Signed coordinates are
    taken modulo the positive period after forming the entire expression. -/
def squareResidues (a m d h r : ℕ) :=
  ∃ x s u : ℤ, 0 ≤ x ∧ x < (a:ℤ) ∧ 0 ≤ s ∧ s < (a:ℤ) ∧ 0 ≤ u ∧ u ≤ 1 ∧
    ((a:ℤ)+(s-x)*m+x+u*d) % (period a m h : ℤ) = r

/-- The thresholded two-square set for general parameters. -/
def V (a m d h : ℕ) := Periodic a (period a m h) (squareResidues a m d h)

/-- Lemma 2.3 specialized to the actual two-square residue expression.
    The statement applies even without the separation constraints. -/
theorem twoSquareCriterion {K : ℕ → Prop} {a m d h : ℕ} (ha : 2 ≤ a) (hh : 1 ≤ h)
    (valid : ∀ k, K k → 2 ≤ k) :
    Audit.Greedy.W K a = V a m d h ↔
      (∀ k, K k → ¬ ModCollision (period a m h) (squareResidues a m d h) k) ∧
      FirstCoverage K a (period a m h) (squareResidues a m d h) :=
  periodicCriterion (by omega) (by unfold period; omega) valid

end Squares
