import Rays

/-! An unbounded family of examples attaining the cutoff of Corollary 7.1. -/
namespace Squares

/-- The sharpness family indexed by j ≥ 12. -/
def Sharp (j k : ℕ) := k = 2 ∨ k = 4 ∨ k = 5 ∨ k = 7 ∨ k = 8 ∨
  (10 ≤ k ∧ k ≤ j-2) ∨ k = j ∨ k = 4*j-7

variable {K : ℕ → Prop} {a j : ℕ}

/-- The examples satisfy exactly the structural hypotheses of the third branch. -/
theorem sharpStructure (hj : 12 ≤ j) : Third (Sharp j) (4*j-7) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩ <;> unfold Sharp <;> intros <;> omega

/-- For k ≥ 5 a successor at most k+2 always passes the gap test. -/
theorem shortGap {k n : ℕ} (ha : 2 ≤ a) (h : 5 ≤ k) (u : n ≤ k+2) :
    (n:ℤ)*a ≤ edge K a k := by
  apply le_trans _ (edgeLimits K a (by omega) k).1
  have z := mul_le_mul_of_nonneg_left (show 2 ≤ (a:ℤ) by omega)
    (show 0 ≤ 4*(k:ℤ)-6-n by omega)
  unfold G
  linarith only [z,show (n:ℤ) ≤ (k:ℤ)+2 by omega,show 5 ≤ (k:ℤ) by omega]

/-- The final gap alone determines membership for the sharpness family. -/
theorem sharpRay (hj : 12 ≤ j) (ha : 2 ≤ a) : Member (Sharp j) a ↔ j-1 ≤ a := by
  have s := sharpStructure hj
  have p : Choice (Sharp j) 7 (-1) := .inr (.inr ⟨rfl,rfl,s.seven,s.extra⟩)
  have z : ((4*j-7:ℕ):ℤ) = 4*(j:ℤ)-7 := by omega
  have e : edge (Sharp j) a j = G j a := by
    unfold edge; rw [if_neg (show ¬ Sharp j (j-1) by unfold Sharp; omega)]
  have c : Consecutive (Sharp j) j (4*j-7) := by
    refine ⟨?_,?_,by omega,?_⟩ <;> unfold Sharp <;> intros <;> omega
  constructor
  · intro mem
    have h := ((thirdIff s.toFamily ha).mp ⟨p,mem⟩).2 j _ c (by omega)
    rw [e,z] at h; unfold G at h
    have : (j:ℤ)-1 ≤ a := by linarith only [h]
    omega
  · intro l
    refine ((thirdIff s.toFamily ha).mpr ⟨s,?_⟩).2
    rintro k n ⟨u,v,b,con⟩ h
    by_cases big : k = j
    · subst k
      have r := s.cap n v
      apply le_trans (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr r) (Int.natCast_nonneg a))
      rw [e,z]; unfold G
      linarith only [show (j:ℤ)-1 ≤ a by omega]
    apply shortGap ha h
    by_contra t
    unfold Sharp at u v
    have step : Sharp j (k+1) ∨ Sharp j (k+2) := by unfold Sharp; omega
    rcases step with y|y
    · exact con (k+1) (by omega) (by omega) y
    · exact con (k+2) (by omega) (by omega) y

/-- Infinitely many distinct maxima change membership at ceil(t/4). -/
theorem sharpCutoff (N : ℕ) :
    ∃ t K, N < t ∧ Family K t ∧ ¬ Member K ((t+3)/4-1) ∧ Member K ((t+3)/4) := by
  let j := N+12
  have l : 12 ≤ j := by unfold j; omega
  refine ⟨4*j-7,Sharp j,by unfold j; omega,(sharpStructure l).toFamily,?_,?_⟩
  · rw [sharpRay l (by omega)]; omega
  · rw [sharpRay l (by omega)]; omega

end Squares
