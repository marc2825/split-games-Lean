import Criteria

/-! Long gaps identify the row origins in the cyclic word. -/
namespace Squares.Grid
variable (g : Grid) {x i e : ℤ}

/-- Membership at displacement x from a, extended periodically in both directions. -/
def Hit (x : ℤ) :=
  squareResidues g.a g.m g.d g.h (((g.a:ℤ)+x)%(g.P:ℤ)).toNat

/-- Relate the cyclic word to the thresholded set. -/
theorem hitNat {n : ℕ} (l : g.a ≤ n) (e : (n:ℤ) = g.a+x) :
    g.Hit x ↔ g.Accept n := by
  unfold Hit Accept V Audit.Greedy.Periodic P
  rw [← e,← Int.natCast_mod,Int.toNat_natCast,and_iff_right l]

/-- Adding an arbitrary multiple of P preserves the word. -/
theorem cycle (x t : ℤ) : g.Hit (x+t*g.P) ↔ g.Hit x := by
  unfold Hit; rw [← add_assoc,Int.add_mul_emod_self_right]

/-- First-period membership in displacement coordinates. -/
theorem hitRow (il : 0 ≤ i) (iu : i ≤ g.L) (el : 0 ≤ e) (eu : e < g.m)
    (u : i*g.m+e < g.P) : g.Hit (i*g.m+e) ↔ g.Row i e := by
  have := mul_nonneg il (Int.natCast_nonneg g.m)
  let n := (g.a+(i*g.m+e) : ℤ).toNat
  have eq : (n:ℤ) = g.a+(i*g.m+e) := Int.toNat_of_nonneg (by omega)
  rw [g.hitNat (by omega : g.a ≤ n) eq]
  exact g.rowIff (by omega) il iu el eu (by omega)

/-- Origins of rows zero through L lie in the first period and are accepted. -/
theorem origin (il : 0 ≤ i) (iu : i ≤ g.L) :
    0 ≤ i*g.m ∧ i*g.m < g.P ∧ g.Hit (i*g.m) := by
  have bd := g.bounds
  have lo := mul_nonneg il (Int.natCast_nonneg g.m)
  have hi := mul_le_mul_of_nonneg_right iu (Int.natCast_nonneg g.m)
  have u : i*g.m < g.P := by rw [g.periodEq]; omega
  refine ⟨lo,u,?_⟩
  rw [← add_zero (i*g.m),g.hitRow il iu le_rfl (by omega) (by omega)]
  unfold Row; omega

/-- Distance from the last point of a full row to the next row. -/
def gap := (g.m:ℤ)-g.h-g.d-g.L

/-- A point preceded by at least gap−1 missing positions. -/
def Marker (x : ℤ) := g.Hit x ∧ ∀ y, x-g.gap < y → y < x → ¬g.Hit y

/-- The origins of rows 1 through L follow long gaps. -/
theorem originMarker (il : 1 ≤ i) (iu : i ≤ g.L) : g.Marker (i*g.m) := by
  have bd := g.bounds
  obtain ⟨_,top,ok⟩ := g.origin (by omega) iu
  refine ⟨ok,?_⟩
  intro y lo hi a
  unfold gap at lo
  let e := y-(i-1)*g.m
  have eq : y = (i-1)*g.m+e := by unfold e; ring
  have last : (i-1)*g.m = i*g.m-g.m := by ring
  have r := (g.hitRow (show 0 ≤ i-1 by omega) (by omega)
    (show 0 ≤ e by omega) (by omega) (by omega)).mp (eq ▸ a)
  unfold Row at r
  omega

/-- No other point in the first period follows a long gap.
    In particular the gap at the period boundary has length H. -/
theorem markerOrigin (xl : 0 ≤ x) (xu : x < g.P) (mark : g.Marker x) :
    ∃ j : ℤ, 1 ≤ j ∧ j ≤ g.L ∧ x = j*g.m := by
  obtain ⟨i,e,rfl,il,iu,el,eu⟩ := g.coords xl xu
  have bd := g.bounds
  obtain ⟨ok,empty⟩ := mark
  have r := (g.hitRow il iu el eu xu).mp ok
  have upper : e < g.gap := by unfold Row at r; unfold gap; omega
  have ez : e = 0 := by
    by_contra t
    exact empty (i*g.m) (by omega) (by omega) (g.origin il iu).2.2
  subst e
  rw [add_zero] at empty ⊢
  refine ⟨i,?_,iu,rfl⟩
  by_contra t
  have i0 : i = 0 := by omega
  rw [i0,zero_mul] at empty
  apply empty (-(g.h:ℤ)) (by unfold gap; omega) (by omega)
  apply (g.cycle _ 1).mp
  rw [g.periodEq,show -(g.h:ℤ)+1*(g.L*g.m+g.h) = g.L*g.m by ring]
  exact (g.origin (by omega) le_rfl).2.2

end Squares.Grid
