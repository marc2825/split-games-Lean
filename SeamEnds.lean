import Seam

/-! The last three intervals of Lemma 3.3. -/
namespace Squares.Seam
open Audit
variable {a k j x : ℤ}

def Reach (a k x : ℤ) :=
  ∃ j, 0 ≤ j ∧ j ≤ k ∧ lo a k j ≤ x ∧ x ≤ hi a k j

/-- Equivalence with ordinary sums over the natural numbers. -/
theorem reachIff {a k n : ℕ} (ha : 2 ≤ a) :
    SumOf (Block a (4*a-1)) k n ↔ Reach a k n := by
  rw [decompose ha]
  exact ⟨fun ⟨j,h⟩ => ⟨j,h.1,h.2.1,(copiesIff ha h.1 h.2.1).mp h⟩,
    fun ⟨j,l,u,v⟩ => ⟨j,(copiesIff ha l u).mpr v⟩⟩

/-- The two forms of gₖ. -/
theorem formula (a k : ℤ) : G k a = k*(4*a-1)-6*a+1 := by unfold G; ring

/-- Consecutive intervals join up through j = k−3. -/
theorem step (ha : 2 ≤ a) (u : j ≤ k-4) : lo a k (j+1) ≤ hi a k j+1 := by
  have := mul_le_mul_of_nonneg_right (show 4 ≤ k-j by omega) (show 0 ≤ a-1 by omega)
  unfold lo hi; linarith only [this,ha]

/-- The full initial interval of k-fold sums. -/
theorem main (ha : 2 ≤ a) (hk : 3 ≤ k) : Span (Reach a k) (k*a) (G k a-1) := by
  rw [show k*a = lo a k 0 by unfold lo; ring,
      show G k a-1 = hi a k (k-3) by unfold G hi; ring]
  exact sweep (by omega) (fun v l u x p q => ⟨v,l,by omega,p,q⟩)
    (fun v _ c => step ha (by omega))

/-- Endpoints on either side of the two holes. -/
theorem ends (a k : ℤ) :
    hi a k (k-3) = G k a-1 ∧ lo a k (k-2) = G k a+1 ∧
    hi a k (k-2) = G k a+2*a-1 ∧ lo a k (k-1) = G k a+3*a := by
  unfold hi lo G; refine ⟨?_,?_,?_,?_⟩ <;> ring

/-- The isolated-point count k−2 covers the central interval. -/
theorem middle (hk : 2 ≤ k) : Span (Reach a k) (G k a+1) (G k a+2*a-1) := by
  obtain ⟨_,l,u,_⟩ := ends a k
  intro x p q
  exact ⟨k-2,by omega,by omega,by omega,by omega⟩

/-- Neither hole is a k-fold sum. -/
theorem holes (ha : 2 ≤ a) (h : Reach a k x) :
    x ≠ G k a ∧ x ≠ G k a+2*a+1 := by
  obtain ⟨j,_,_,l,u⟩ := h
  obtain ⟨m,n,p,q⟩ := ends a k
  rcases lt_trichotomy j (k-2) with b|rfl|b
  · have := mul_le_mul_of_nonneg_left (show j ≤ k-3 by omega) (show 0 ≤ 2*a by omega)
    unfold hi at m u; omega
  · omega
  · have := mul_le_mul_of_nonneg_right (show k-1 ≤ j by omega) (show 0 ≤ 3*a-1 by omega)
    unfold lo at l q; omega

/-- Length k−1 covers the two endpoints missing around J_{k,k−2}. -/
theorem flank (ha : 2 ≤ a) (hk : 2 ≤ k) :
    Reach a (k-1) (G k a) ∧ Reach a (k-1) (G k a+2*a) := by
  constructor
  · refine ⟨k-2,by omega,by omega,?_,?_⟩ <;> simp only [lo,hi,G] <;> linarith only [ha]
  · refine ⟨k-1,by omega,by omega,?_,?_⟩ <;> simp only [lo,hi,G] <;> linarith only [ha]

/-- Simple global bounds on a sum. -/
theorem limits (ha : 2 ≤ a) (h : Reach a k x) : k*a ≤ x ∧ x ≤ k*(4*a-1) := by
  obtain ⟨j,jl,ju,l,u⟩ := h
  have := mul_nonneg jl (show 0 ≤ 3*a-1 by omega)
  have e := mul_le_mul_of_nonneg_left ju (show 0 ≤ 2*a by omega)
  unfold lo hi at *
  constructor <;> linarith only [l,u,e,this]

end Squares.Seam
