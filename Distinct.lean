import Gaps

/-! Distinctness of the lattice residues and a bijective count. -/
namespace Squares.Grid
variable (g : Grid) {x s w y t v : ℤ}

def Triple (x s w : ℤ) := 0 ≤ x ∧ x < (g.a:ℤ) ∧ 0 ≤ s ∧ s < (g.a:ℤ) ∧ 0 ≤ w ∧ w ≤ 1

def point (x s w : ℤ) := (g.a:ℤ)+(s-x)*g.m+x+w*g.d

/-- All representatives lie in an interval shorter than two periods. -/
theorem pointBounds (u : g.Triple x s w) :
    g.a-g.L*g.m ≤ g.point x s w ∧ g.point x s w ≤ g.a+g.L*g.m+g.d := by
  have bd := g.bounds
  have l : g.L = (g.a:ℤ)-1 := rfl
  unfold Triple at u
  have lo := mul_le_mul_of_nonneg_right (show -g.L ≤ s-x by omega) (Int.natCast_nonneg g.m)
  rw [neg_mul] at lo
  have ww : 0 ≤ w*g.d ∧ w*g.d ≤ (g.d:ℤ) := by
    rcases (show w = 0 ∨ w = 1 by omega) with rfl|rfl <;> simp
  unfold point
  by_cases a : x = 0
  · have := mul_le_mul_of_nonneg_right (show s-x ≤ g.L by omega) (Int.natCast_nonneg g.m)
    omega
  have hi := mul_le_mul_of_nonneg_right (show s-x+1 ≤ g.L by omega) (Int.natCast_nonneg g.m)
  rw [add_mul,one_mul] at hi; omega

/-- Two points with the same residue have identical coordinates. -/
theorem distinct (u : g.Triple x s w) (z : g.Triple y t v)
    (e : g.point x s w%(g.P:ℤ) = g.point y t v%(g.P:ℤ)) :
    x = y ∧ s = t ∧ w = v := by
  obtain ⟨r,d⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e)
  have bd := g.bounds
  have p := g.periodEq
  have a := g.pointBounds u
  have b := g.pointBounds z
  have lim : -1 ≤ r ∧ r ≤ 1 := by
    have pp := Int.natCast_nonneg g.P
    constructor
    · by_contra c
      have h := mul_le_mul_of_nonneg_left (show r ≤ -2 by omega) pp
      linarith only [h,p,a.1,b.2,d,bd.2.2.1,bd.2.2.2.1]
    · by_contra c
      have h := mul_le_mul_of_nonneg_left (show 2 ≤ r by omega) pp
      linarith only [h,p,a.2,b.1,d,bd.2.2.1,bd.2.2.2.1]
  let j := s-x-(t-y)-r*g.L
  let off := r*g.h-(w-v)*g.d-x+y
  have eq : j*g.m = off := by
    rw [p] at d; unfold point at d
    unfold j off; linarith only [d]
  have l : g.L = (g.a:ℤ)-1 := rfl
  unfold Triple at u z
  have rh : -(g.h:ℤ) ≤ r*g.h ∧ r*g.h ≤ (g.h:ℤ) := by
    rcases (show r = -1 ∨ r = 0 ∨ r = 1 by omega) with rfl|rfl|rfl <;> simp
  have wd : -(g.d:ℤ) ≤ (w-v)*g.d ∧ (w-v)*g.d ≤ (g.d:ℤ) := by
    rcases (show w-v = -1 ∨ w-v = 0 ∨ w-v = 1 by omega) with h|h|h <;> simp [h]
  have tight : -(g.m:ℤ) < off ∧ off < g.m := by unfold off; omega
  have j0 : j = 0 := by
    rcases lt_trichotomy j 0 with neg|zero|pos
    · have h := mul_le_mul_of_nonneg_right (show j ≤ -1 by omega) (Int.natCast_nonneg g.m)
      rw [neg_one_mul] at h; omega
    · exact zero
    · have h := mul_le_mul_of_nonneg_right (show 1 ≤ j by omega) (Int.natCast_nonneg g.m)
      rw [one_mul] at h; omega
  rw [j0,zero_mul] at eq
  unfold off at eq
  unfold j at j0
  rcases (show r = -1 ∨ r = 0 ∨ r = 1 by omega) with rfl|rfl|rfl <;>
    rcases (show w-v = -1 ∨ w-v = 0 ∨ w-v = 1 by omega) with h|h|h <;>
    simp only [h,zero_mul,one_mul,neg_one_mul] at eq j0 <;> omega

end Squares.Grid
