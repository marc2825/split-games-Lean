import LongSums

/-! First missing sum after a consecutive collection of lengths. -/
namespace Squares
open Seam

/-- Consecutive elements of the length set. -/
def Consecutive (K : ℕ → Prop) (i j : ℕ) :=
  K i ∧ K j ∧ i < j ∧ ∀ h, i < h → h < j → ¬ K h

/-- First hole of the k-block after inserting sums of length k−1 if allowed. -/
noncomputable def edge (K : ℕ → Prop) (a : ℤ) (k : ℕ) : ℤ := by
  classical
  exact if K (k-1) then G k a + 2*a+1 else G k a

def Gaps (K : ℕ → Prop) (a : ℤ) :=
  ∀ i j, Consecutive K i j → 5 ≤ i → (j:ℤ)*a ≤ edge K a i

def Clear (K : ℕ → Prop) (m d a : ℤ) := ∀ k, K k → ¬ Test m d k a

variable {K : ℕ → Prop} {k j : ℕ} {a m d : ℤ}

/-- The arithmetic checks of Section 6 use the same gap condition. -/
theorem checksIff : Checks K m d a ↔ Clear K m d a ∧ Gaps K a := by
  classical
  unfold Checks Clear Gaps
  apply and_congr_right
  intro _
  constructor
  · rintro h i j ⟨v,w,l,c⟩ hi
    unfold edge G; split
    · rename_i yes
      have z := h i j v w hi l c 1 (fun _ => rfl) (fun n => (n yes).elim)
      linarith only [z]
    · rename_i no
      have z := h i j v w hi l c 0 (fun u => (no u).elim) (fun _ => rfl)
      linarith only [z]
  · intro h i j v w hi l c e y n
    have z := h i j ⟨v,w,l,c⟩ hi
    unfold edge G at z
    split at z
    · rename_i b; rw [y b]; linarith only [z]
    · rename_i b; rw [n b]; linarith only [z]

/-- Bounds for both choices of endpoint. -/
theorem edgeLimits (K : ℕ → Prop) (a : ℤ) (ha : 2 ≤ a) (k : ℕ) :
    G k a ≤ edge K a k ∧ edge K a k ≤ G k a+2*a+1 := by
  unfold edge; split <;> omega

/-- The endpoint lies strictly after p once k is at least four. -/
theorem edgeAfter (K : ℕ → Prop) (ha : 2 ≤ a) (hk : 4 ≤ k) :
    4*a-1 < edge K a k := by
  have z := edgeLimits K a ha k
  rw [formula] at z
  have b := mul_le_mul_of_nonneg_right (show 4 ≤ (k:ℤ) by omega) (show 0 ≤ 4*a-1 by omega)
  linarith only [z.1,b,ha]

/-- A length up to k never covers the indicated first hole. -/
theorem edgeMiss (ha : 2 ≤ a) (hk : 4 ≤ k) (hj : K j) (le : j ≤ k) :
    ¬ Reach a j (edge K a k) := by
  intro w
  have p : 0 ≤ 4*a-1 := by omega
  by_cases eq : j = k
  · subst j; have h := holes ha w
    unfold edge at h; split at h <;> omega
  have u := (limits ha w).2
  unfold edge at u
  rw [formula] at u
  split at u
  · have h := mul_le_mul_of_nonneg_right (show (j:ℤ) ≤ k-1 by omega) p
    linarith only [u,h]
  · rename_i no
    have ne : j ≠ k-1 := fun e => no (e ▸ hj)
    have h := mul_le_mul_of_nonneg_right (show (j:ℤ) ≤ k-2 by omega) p
    linarith only [u,h,ha]

/-- Length k and the optional k−1 fill all points through the predecessor of the edge. -/
theorem edgeFill (ha : 2 ≤ a) (hk : 4 ≤ k) (v : K k) :
    Span (fun x => ∃ j : ℕ, K j ∧ Reach a j x) ((k:ℤ)*a) (edge K a k-1) := by
  intro x l u
  have t : 3 ≤ (k:ℤ) := by omega
  by_cases b : x < G k a
  · exact ⟨k,v,main ha t x l (by omega)⟩
  unfold edge at u
  split at u
  · rename_i y
    by_cases w : G k a < x ∧ x < G k a+2*a
    · exact ⟨k,v,middle (by omega) x (by omega) (by omega)⟩
    refine ⟨k-1,y,?_⟩
    rw [show ((k-1:ℕ):ℤ) = (k:ℤ)-1 by omega]
    have f := flank ha (by omega : 2 ≤ (k:ℤ))
    rcases (show x = G k a ∨ x = G k a+2*a by omega) with rfl|rfl
    · exact f.1
    · exact f.2
  · omega

end Squares
