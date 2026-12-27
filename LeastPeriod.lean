import Gaps

/-! Least eventual period, S Lemma 2.2. -/
namespace Squares.Grid
variable (g : Grid)

/-- A period from the threshold onwards, possibly with a later starting point. -/
def Repeats (d n₀ : ℕ) := ∀ n, n₀ ≤ n → (g.Accept n ↔ g.Accept (n+d))

/-- An eventual period preserves the entire cyclic word, by lifting each
    displacement to a sufficiently late copy of the period. -/
theorem liftShift {d n₀ : ℕ} (h : g.Repeats d n₀) (x : ℤ) :
    g.Hit x ↔ g.Hit (x+d) := by
  let t := (n₀:ℤ)+|x|
  have p : 1 ≤ (g.P:ℤ) := by have := (g.origin (i:=0) le_rfl (by have := g.bounds; omega)); omega
  have := neg_le_abs x
  have := abs_nonneg x
  have tt := mul_le_mul_of_nonneg_left p (show 0 ≤ t by unfold t; omega)
  rw [mul_one] at tt
  have hi : (n₀:ℤ) ≤ x+t*g.P := by unfold t at *; omega
  let n := (g.a+(x+t*g.P) : ℤ).toNat
  have eq : (n:ℤ) = g.a+(x+t*g.P) := Int.toNat_of_nonneg (by omega)
  rw [← g.cycle x t,← g.cycle (x+d) t,g.hitNat (by omega : g.a ≤ n) eq,
    g.hitNat (by omega : g.a ≤ n+d) (by rw [Int.natCast_add]; omega)]
  exact h n (by omega)

/-- Every symmetry of the cyclic word preserves its gap markers. -/
theorem shiftMarker {s x : ℤ} (h : ∀ z, g.Hit z ↔ g.Hit (z+s)) (w : g.Marker x) :
    g.Marker (x+s) := by
  refine ⟨(h x).mp w.1,?_⟩
  intro y yl yu a
  apply w.2 (y-s) (by omega) (by omega)
  exact (h (y-s)).mpr (by rwa [sub_add_cancel])

/-- The first and last marked rows suffice to force a shift to be
    a multiple of the period. This also covers the single marked row L = 1. -/
theorem rigid {s : ℤ} (h : ∀ z, g.Hit z ↔ g.Hit (z+s)) : (g.P:ℤ) ∣ s := by
  have bd := g.bounds
  have start := g.originMarker (i:=1) le_rfl (by omega)
  rw [one_mul] at start
  have pp : 0 < (g.P:ℤ) := by
    obtain ⟨l,u,_⟩ := g.origin (i:=1) (by omega) (by omega)
    omega
  let t := ((g.m:ℤ)+s)/g.P
  have norm : (g.m:ℤ)+s+(-t)*g.P = ((g.m:ℤ)+s)%g.P := by
    unfold t
    rw [Int.emod_def]; ring
  have turn := g.shiftMarker (s:=(-t)*g.P) (fun z => (g.cycle z _).symm)
    (g.shiftMarker h start)
  rw [norm] at turn
  obtain ⟨j,jl,ju,ej⟩ := g.markerOrigin (Int.emod_nonneg _ (ne_of_gt pp))
    (Int.emod_lt_of_pos _ pp) turn
  have r : s = (j-1)*g.m+t*g.P := by linarith only [norm,ej]
  by_cases e : j = 1
  · exact ⟨t,by rw [e] at r; linarith only [r]⟩
  have final := g.originMarker (i:=g.L) (by omega) le_rfl
  have turn2 := g.shiftMarker (s:=(-(t+1))*g.P) (fun z => (g.cycle z _).symm)
    (g.shiftMarker h final)
  have norm2 : g.L*g.m+s+(-(t+1))*g.P = (j-1)*g.m-g.h := by
    rw [r,g.periodEq]; ring
  rw [norm2] at turn2
  have lim := mul_le_mul_of_nonneg_right (show 1 ≤ j-1 by omega) (Int.natCast_nonneg g.m)
  rw [one_mul] at lim
  have hi := (g.origin (i:=j-1) (by omega) (by omega)).2.1
  obtain ⟨u,_,_,f⟩ := g.markerOrigin (by omega) (by omega) turn2
  have same := g.uniqueRow (i:=j-1) (j:=u)
    (show 0 ≤ (0:ℤ) ∧ (0:ℤ) < g.m by omega)
    (show 0 ≤ (g.h:ℤ) ∧ (g.h:ℤ) < g.m by omega)
    (by omega)
  omega

/-- P is itself a period and divides every positive eventual period. -/
theorem leastPeriod : g.Repeats g.P g.a ∧ 0 < g.P ∧
    ∀ d n₀, 1 ≤ d → g.a ≤ n₀ → g.Repeats d n₀ → g.P ∣ d := by
  refine ⟨?_,?_,?_⟩
  · intro n nl
    unfold Accept V Audit.Greedy.Periodic P
    rw [Nat.add_mod_right,and_iff_right nl,and_iff_right (by omega : g.a ≤ n+period g.a g.m g.h)]
  · have := (g.origin (i:=0) le_rfl (by have := g.bounds; omega)); omega
  · intro d n₀ _ _ h
    exact_mod_cast g.rigid (g.liftShift h)

end Squares.Grid
