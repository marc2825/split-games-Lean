import TwoIntervals

/-! Threshold quantifiers for Proposition 9.3. -/
namespace Strips
open Audit.Greedy
variable {K : ℕ → Prop} {a u t : ℕ}

/-- Move the constant term in the link inequality to the other side
without truncated subtraction. -/
theorem linkForm (ha : 2 ≤ a) (i j : ℕ) :
    j*a ≤ i*(5*a-2)+1 ↔ j*a+2*i ≤ 5*i*a+1 := by
  have h : i*(5*a-2)+2*i = 5*i*a := by
    rw [Nat.mul_comm 2 i,← Nat.mul_add,Nat.sub_add_cancel (by omega : 2 ≤ 5*a),
        Nat.mul_comm 5 i,Nat.mul_assoc]
  omega

/-- The formula holds at every threshold if and only if the successor
never exceeds four times its predecessor and the first length is 5 or 6. -/
theorem allThresholds (f : Family K u t) :
    (∀ b, 2 ≤ b → W K b = Copies b t) ↔ (u = 5 ∨ u = 6) ∧
    ∀ i j, u ≤ i → Squares.Consecutive K i j → j ≤ 4*i := by
  constructor
  · intro w
    obtain ⟨h,c⟩ := (criterion f (by decide : 2 ≤ 2)).mp (w 2 le_rfl)
    refine ⟨h,fun i j l v => ?_⟩
    have := c i j l v
    omega
  rintro ⟨h,c⟩ b hb
  refine (criterion f hb).mpr ⟨h,?_⟩
  intro i j l v
  apply (linkForm hb i j).mpr
  have y := Nat.mul_le_mul_right b (c i j l v)
  have z := Nat.mul_le_mul_left i hb
  rw [Nat.mul_assoc] at y ⊢
  omega

/-- A single uniform cutoff 2t suffices when every successor is
strictly below five times its predecessor. -/
theorem eventually (f : Family K u t) :
    (∃ N : ℕ, ∀ b, N ≤ b → W K b = Copies b t) ↔ (u = 5 ∨ u = 6) ∧
    ∀ i j, u ≤ i → Squares.Consecutive K i j → j ≤ 5*i-1 := by
  constructor
  · rintro ⟨N,w⟩
    obtain ⟨h,c⟩ := (criterion f (show 2 ≤ N+2 by omega)).mp (w (N+2) (by omega))
    refine ⟨h,fun i j l v => ?_⟩
    have := f.low
    have := (linkForm (by omega : 2 ≤ N+2) i j).mp (c i j l v)
    by_contra bad
    have := Nat.mul_le_mul_right (N+2) (show 5*i ≤ j by omega)
    omega
  rintro ⟨h,c⟩
  refine ⟨2*t,?_⟩
  intro b hb
  have := f.bounds
  have ha : 2 ≤ b := by omega
  refine (criterion f ha).mpr ⟨h,?_⟩
  intro i j l v
  apply (linkForm ha i j).mpr
  have := (f.bounds.2.2 _ v.1).2
  have := c i j l v
  have e := Nat.mul_le_mul_right b (show j+1 ≤ 5*i by omega)
  rw [Nat.succ_mul] at e
  omega

end Strips
