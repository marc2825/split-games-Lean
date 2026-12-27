import ResidueCount

/-! Run starts for both the first-period interval and the cyclic word. -/
namespace Squares.Grid
variable (g : Grid) {i e : ℤ}

/-- A run starts at an accepted site with no accepted predecessor.
    In the linear interpretation the left endpoint needs no predecessor test. -/
def Start (cyclic : Bool) (x : ℤ) :=
  0 ≤ x ∧ x < g.P ∧ g.Hit x ∧ ((cyclic = false ∧ x = 0) ∨ ¬g.Hit (x-1))

def Left (i e : ℤ) :=
  (i < g.L ∧ (e = 0 ∨ e = g.h+(g.L-i) ∨ e = g.d ∨ e = (g.h:ℤ)+g.d+(g.L-i))) ∨
  (i = 0 ∧ e = g.C) ∨ (i = g.L ∧ e = 0)

/-- Neither consecutive rows nor consecutive periods merge runs. -/
theorem beforeOrigin (il : 0 ≤ i) (iu : i ≤ g.L) : ¬g.Hit (i*g.m-1) := by
  have bd := g.bounds
  by_cases l : 1 ≤ i
  · exact (g.originMarker l iu).2 _ (by unfold gap; omega) (by omega)
  have a : i = 0 := by omega
  rw [a,zero_mul,zero_sub,← g.cycle (-1) 1,g.periodEq]
  rw [show -1+1*(g.L*g.m+g.h) = g.L*g.m+((g.h:ℤ)-1) by ring]
  rw [g.hitRow (by omega) le_rfl (by omega) (by omega) (by rw [g.periodEq]; omega)]
  unfold Row; omega

/-- The run starts in a row are exactly its left endpoints. -/
theorem startIff (cyclic : Bool) (il : 0 ≤ i) (iu : i ≤ g.L)
    (el : 0 ≤ e) (eu : e < g.m) (u : i*g.m+e < g.P) :
    g.Start cyclic (i*g.m+e) ↔ g.Left i e := by
  have bd := g.bounds
  have lo := mul_nonneg il (Int.natCast_nonneg g.m)
  by_cases z : e = 0
  · subst e
    rw [add_zero]
    exact iff_of_true ⟨lo,by omega,(g.origin il iu).2.2,.inr (g.beforeOrigin il iu)⟩
      (by unfold Left; omega)
  have p := g.hitRow il iu (show 0 ≤ e-1 by omega) (by omega) (by omega)
  have h := g.hitRow il iu el eu u
  have nz : i*g.m+e ≠ 0 := by omega
  unfold Start
  rw [show i*g.m+e-1 = i*g.m+(e-1) by ring,p,h]
  simp only [nz,and_false,false_or]
  unfold Row Left; omega

end Squares.Grid
