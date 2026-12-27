import SmallProof

/-! Collision tests at the three thresholds in Proposition 9.2. -/
namespace Squares.Small

set_option Elab.async false
set_option maxHeartbeats 800000

/-- The only possible lengths through 16. -/
theorem choices (s : Flags) (k : ℕ) (v : s.set k) :
    k = 2 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 := by
  have := (included s).2.2.2 k v
  have : k ≠ 3 := fun h => (included s).2.2.1 (h ▸ v)
  omega

/-- Excluded inclusion bits on branch (6,0) at threshold 2. -/
theorem clear602 (s : Flags) : Clear s.set 6 0 2 ↔
    s.b7 ≠ true ∧ s.b9 ≠ true ∧ s.b15 ≠ true := by
  constructor
  · intro h
    exact ⟨fun v => h 7 v (by norm_num [Test,B,W,Z]),
      fun v => h 9 v (by norm_num [Test,B,W,Z]),
      fun v => h 15 v (by norm_num [Test,B,W,Z])⟩
  · rintro ⟨b7,b9,b15⟩ k v w
    rcases choices s k v with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals contradiction

/-- Excluded inclusion bits on branch (6,0) at threshold 3. -/
theorem clear603 (s : Flags) : Clear s.set 6 0 3 ↔
    s.b7 ≠ true ∧ s.b9 ≠ true ∧ s.b13 ≠ true ∧ s.b15 ≠ true := by
  constructor
  · intro h
    exact ⟨fun v => h 7 v (by norm_num [Test,B,W,Z]),
      fun v => h 9 v (by norm_num [Test,B,W,Z]),
      fun v => h 13 v (by norm_num [Test,B,W,Z]),
      fun v => h 15 v (by norm_num [Test,B,W,Z])⟩
  · rintro ⟨b7,b9,b13,b15⟩ k v w
    rcases choices s k v with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals contradiction

/-- Excluded inclusion bits on branch (6,0) at threshold 4. -/
theorem clear604 (s : Flags) : Clear s.set 6 0 4 ↔
    s.b7 ≠ true ∧ s.b9 ≠ true ∧ s.b13 ≠ true ∧ s.b15 ≠ true := by
  constructor
  · intro h
    exact ⟨fun v => h 7 v (by norm_num [Test,B,W,Z]),
      fun v => h 9 v (by norm_num [Test,B,W,Z]),
      fun v => h 13 v (by norm_num [Test,B,W,Z]),
      fun v => h 15 v (by norm_num [Test,B,W,Z])⟩
  · rintro ⟨b7,b9,b13,b15⟩ k v w
    rcases choices s k v with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals contradiction

/-- Excluded inclusion bits on branch (6,1) at threshold 2. -/
theorem clear612 (s : Flags) : Clear s.set 6 1 2 ↔
    s.b6 ≠ true ∧ s.b8 ≠ true ∧ s.b10 ≠ true ∧ s.b13 ≠ true ∧ s.b15 ≠ true := by
  constructor
  · intro h
    exact ⟨fun v => h 6 v (by norm_num [Test,B,W,Z]),
      fun v => h 8 v (by norm_num [Test,B,W,Z]),
      fun v => h 10 v (by norm_num [Test,B,W,Z]),
      fun v => h 13 v (by norm_num [Test,B,W,Z]),
      fun v => h 15 v (by norm_num [Test,B,W,Z])⟩
  · rintro ⟨b6,b8,b10,b13,b15⟩ k v w
    rcases choices s k v with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals contradiction

/-- Excluded inclusion bits on branch (6,1) at threshold 3. -/
theorem clear613 (s : Flags) : Clear s.set 6 1 3 ↔
    s.b6 ≠ true ∧ s.b8 ≠ true ∧ s.b9 ≠ true ∧ s.b10 ≠ true ∧ s.b11 ≠ true ∧ s.b13 ≠ true ∧ s.b15 ≠ true ∧ s.b16 ≠ true := by
  constructor
  · intro h
    exact ⟨fun v => h 6 v (by norm_num [Test,B,W,Z]),
      fun v => h 8 v (by norm_num [Test,B,W,Z]),
      fun v => h 9 v (by norm_num [Test,B,W,Z]),
      fun v => h 10 v (by norm_num [Test,B,W,Z]),
      fun v => h 11 v (by norm_num [Test,B,W,Z]),
      fun v => h 13 v (by norm_num [Test,B,W,Z]),
      fun v => h 15 v (by norm_num [Test,B,W,Z]),
      fun v => h 16 v (by norm_num [Test,B,W,Z])⟩
  · rintro ⟨b6,b8,b9,b10,b11,b13,b15,b16⟩ k v w
    rcases choices s k v with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals contradiction

/-- Excluded inclusion bits on branch (6,1) at threshold 4. -/
theorem clear614 (s : Flags) : Clear s.set 6 1 4 ↔
    s.b6 ≠ true ∧ s.b8 ≠ true ∧ s.b9 ≠ true ∧ s.b10 ≠ true ∧ s.b11 ≠ true ∧ s.b13 ≠ true ∧ s.b14 ≠ true ∧ s.b15 ≠ true ∧ s.b16 ≠ true := by
  constructor
  · intro h
    exact ⟨fun v => h 6 v (by norm_num [Test,B,W,Z]),
      fun v => h 8 v (by norm_num [Test,B,W,Z]),
      fun v => h 9 v (by norm_num [Test,B,W,Z]),
      fun v => h 10 v (by norm_num [Test,B,W,Z]),
      fun v => h 11 v (by norm_num [Test,B,W,Z]),
      fun v => h 13 v (by norm_num [Test,B,W,Z]),
      fun v => h 14 v (by norm_num [Test,B,W,Z]),
      fun v => h 15 v (by norm_num [Test,B,W,Z]),
      fun v => h 16 v (by norm_num [Test,B,W,Z])⟩
  · rintro ⟨b6,b8,b9,b10,b11,b13,b14,b15,b16⟩ k v w
    rcases choices s k v with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals contradiction

/-- Only 9 matters on the third branch, independently of the threshold. -/
theorem clearThird (s : Flags) {a : ℕ} (ha : 2 ≤ a) :
    Clear s.set 7 (-1) a ↔ s.b9 ≠ true := by
  constructor
  · intro h v
    exact h 9 v ((thirdBranchTest (by omega : 2 ≤ (a:ℤ)) (by decide : (2:ℤ) ≤ 9)).mpr (.inr rfl))
  intro h k v w
  have p := (family s).valid k v
  rcases (thirdBranchTest (by omega : 2 ≤ (a:ℤ)) (by omega : 2 ≤ (k:ℤ))).mp w with e|e
  · exact (family s).three ((show k = 3 by omega) ▸ v)
  · rw [show k = 9 by omega] at v; exact h v

end Squares.Small
