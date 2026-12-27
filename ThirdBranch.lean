import Squares

/-! Paper: "Greedy K-sum-free sets: A classification of the two-square model".
    Proposition 8.1, first sentence only: on the third row-spacing branch
    (m,d) = (7,-1), with t ≥ 9, the colliding lengths in [2,t] are exactly
    {3, 9, t-1} for every a ≥ 2.

    The proof specializes Proposition 6.1 (`Squares.collisionCriterion`), so the
    collision notion is the residue formulation `Squares.Collision` used there.
    The membership statement (8.1) of Proposition 8.1 and its assertion about
    rays are not formalized here. -/
namespace Squares

/-- Proposition 8.1 (proof, values of the coefficients). On the branch (m,d) = (7,-1),
    with w = ⌈(k-3)/6⌉ (`W`), the parity bit z (`Z`) and B_k = (k+1-8w-3z)/2 (`B`) of
    Proposition 6.1, every length k ≥ 2 falls in exactly one of three cases:
    k = 3 with B_k = 2 and w+z = 0; k = 9 with B_k = 1 and w+z = 1; or B_k ≤ 0 and
    w+z ≥ 1. As in the paper, the proof writes k = 6w+1-z-2r with r ≥ -1, so that
    B_k = 1-w-r-2z. -/
theorem thirdBranchValues {k : ℤ} (hk : 2 ≤ k) :
    (k = 3 ∧ B 7 (-1) k = 2 ∧ W 7 (-1) k + Z 7 (-1) k = 0) ∨
      (k = 9 ∧ B 7 (-1) k = 1 ∧ W 7 (-1) k + Z 7 (-1) k = 1) ∨
      (k ≠ 3 ∧ k ≠ 9 ∧ B 7 (-1) k ≤ 0 ∧ 1 ≤ W 7 (-1) k + Z 7 (-1) k) := by
  unfold B Z W
  norm_num
  -- w = ⌈(k-3)/6⌉ = ⌊(k+2)/6⌋
  generalize hw : (k - 3 + 6 - 1) / 6 = w
  have w1 : 6*w ≤ k + 2 := by omega
  have w2 : k + 2 < 6*w + 6 := by omega
  -- z ∈ {0,1} is the parity bit of 6w+1-k
  generalize hz : (6 * w + 1 - k) % 2 = z
  have z1 : 0 ≤ z ∧ z ≤ 1 := by omega
  -- the paper's r, with 2r + z = 6w + 1 - k
  obtain ⟨r, hr⟩ : ∃ r, 6*w + 1 - k - z = 2*r := ⟨(6*w + 1 - k - z)/2, by omega⟩
  have hk' : k = 6*w + 1 - z - 2*r := by omega
  have rl : -1 ≤ r := by omega
  -- B_k = 1 - w - r - 2z
  have hc : (k + 1 - 8 * w - 3 * z) / 2 = 1 - w - r - 2*z := by
    rw [hk']; omega
  rw [hc]
  clear hw hz hc
  by_cases h3 : k = 3
  · left; omega
  by_cases h9 : k = 9
  · right; left; omega
  right; right
  refine ⟨h3, h9, ?_, ?_⟩ <;> omega

/-- Proposition 8.1 (proof, collision test). On the branch (m,d) = (7,-1), the closed
    collision inequality B_k(a-1) ≥ w+z of Proposition 6.1 (`Test`) holds for a length
    k ≥ 2 exactly when k = 3 or k = 9, for every a ≥ 2. -/
theorem thirdBranchTest {k a : ℤ} (ha : 2 ≤ a) (hk : 2 ≤ k) :
    Test 7 (-1) k a ↔ k = 3 ∨ k = 9 := by
  unfold Test
  rcases thirdBranchValues hk with ⟨rfl, hB, hWZ⟩ | ⟨rfl, hB, hWZ⟩ | ⟨h3, h9, hB, hWZ⟩
  · rw [hB, hWZ]
    constructor
    · intro _; left; rfl
    · intro _; linarith
  · rw [hB, hWZ]
    constructor
    · intro _; right; rfl
    · intro _; linarith
  · constructor
    · intro hT
      exfalso
      have := mul_nonpos_of_nonpos_of_nonneg hB (show (0:ℤ) ≤ a-1 by omega)
      linarith
    · rintro (h | h) <;> contradiction

/-- Proposition 8.1, first sentence (pointwise form). On the branch (m,d) = (7,-1)
    with t ≥ 9 and a ≥ 2, a length n with 2 ≤ n ≤ t collides, in the sense of
    Proposition 6.1, if and only if n ∈ {3, 9, t-1}. -/
theorem thirdBranchCollision {t a : ℤ} (ht : 9 ≤ t) (ha : 2 ≤ a) (n : ℕ)
    (hn : 2 ≤ (n:ℤ)) (nt : (n:ℤ) ≤ t) :
    Collision 7 (-1) t a n ↔ (n:ℤ) = 3 ∨ (n:ℤ) = 9 ∨ (n:ℤ) = t-1 := by
  have br : Branch 7 (-1) := Or.inr (Or.inr ⟨rfl, rfl⟩)
  rw [collisionCriterion br ha (by omega) n hn nt, thirdBranchTest ha hn]
  tauto

/-- Proposition 8.1, first sentence (set form). On the branch (m,d) = (7,-1) with
    t ≥ 9 and a ≥ 2, the set of colliding lengths in [2,t] is exactly {3, 9, t-1}.
    Lengths are natural numbers; they are viewed in ℤ so that t-1 is not truncated. -/
theorem thirdBranchLengths {t a : ℤ} (ht : 9 ≤ t) (ha : 2 ≤ a) :
    {k : ℤ | 2 ≤ k ∧ k ≤ t ∧ ∃ n : ℕ, (n:ℤ) = k ∧ Collision 7 (-1) t a n} =
      {3, 9, t-1} := by
  ext k
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h2, hkt, n, rfl, hc⟩
    exact (thirdBranchCollision ht ha n h2 hkt).1 hc
  · intro h
    have h2 : 2 ≤ k := by omega
    have hkt : k ≤ t := by omega
    have e : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
    refine ⟨h2, hkt, k.toNat, e, ?_⟩
    rw [thirdBranchCollision ht ha k.toNat (by omega) (by omega), e]
    exact h

end Squares
