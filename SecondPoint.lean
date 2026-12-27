import Edges

/-! Necessity of the adjacent length inequalities, Proposition 3.5. -/
namespace Squares.Grid
open Audit Audit.Greedy Seam
variable (g : Grid) {K : ℕ → Prop} {t : ℕ}

/-- Under the greedy law, every integer strictly between p and the
    second isolated point has a representation using the initial block. -/
theorem belowSpot (f : Family K t) (law : Law K g.a g.Accept)
    {x : ℤ} (l : g.p < x) (u : x < g.spot) :
    ∃ k, K k ∧ Reach g.a k x := by
  have bd := g.ordered
  have h : (x.toNat:ℤ) = x := by omega
  have no : ¬g.Accept x.toNat := by
    rw [g.firstRow (by omega)]
    unfold RowZero Block Initial; omega
  have miss : Excluded K g.Accept x.toNat := by
    by_contra w; exact no ((law _).mpr ⟨by omega,w⟩)
  obtain ⟨k,v,s⟩ := miss
  refine ⟨k,v,?_⟩
  rw [← h,← reachIff g.ha,← (g.shape f law).1]
  refine monoSum s ?_
  intro i b w
  rw [g.firstRow (by omega)] at w
  rcases w with w|w|w|w
  · exact w
  all_goals omega

/-- The accepted isolated point itself is in no block sumset. -/
theorem missSpot (f : Family K t) (law : Law K g.a g.Accept)
    {k : ℕ} (v : K k) : ¬ Reach g.a k g.spot := by
  have h := g.ordered
  rw [← reachIff g.ha,← (g.shape f law).1]
  intro s
  have ok : g.Accept g.spot := (g.firstRow (by omega)).mpr (.inr (.inl rfl))
  apply ((law _).mp ok).2
  exact ⟨k,v,monoSum s fun n l w => (g.firstRow (by omega)).mpr (.inl w)⟩

/-- Proposition 3.5(i). The exact value depends on whether t−1 is present. -/
theorem second (f : Family K t) (law : Law K g.a g.Accept) :
    (g.spot:ℤ) = edge K g.a t := by
  have ha : 2 ≤ (g.a:ℤ) := by have := g.ha; omega
  have top := f.cap 4 (g.noThree f.valid law f.three).2
  apply le_antisymm
  · by_contra h
    have p := (g.shape f law).1
    have b := edgeAfter K ha top
    obtain ⟨j,v,w⟩ := g.belowSpot f law (by omega : (g.p:ℤ) < edge K g.a t) (by omega)
    exact edgeMiss ha top v (f.cap j v) w
  · by_contra h
    obtain ⟨j,v,w⟩ := edgeFill ha top f.top _ (g.upper f law) (by omega)
    exact g.missSpot f law v w

/-- Proposition 3.5(ii). A gap violating the condition would leave a
    missing sum strictly below the second isolated point. -/
theorem necessaryGaps (f : Family K t) (law : Law K g.a g.Accept) : Gaps K g.a := by
  rintro i j ⟨_,v,_,con⟩ l
  by_contra h
  have ha : 2 ≤ (g.a:ℤ) := by have := g.ha; omega
  have p := (g.shape f law).1
  have b := edgeAfter K ha (by omega : 4 ≤ i)
  have jt := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (f.cap j v)) (Int.natCast_nonneg g.a)
  have := g.upper f law
  obtain ⟨r,w,s⟩ := g.belowSpot f law (by omega : (g.p:ℤ) < edge K g.a i) (by omega)
  by_cases y : r ≤ i
  · exact edgeMiss ha (by omega) w y s
  have rj : j ≤ r := by by_contra z; exact con r (by omega) (by omega) w
  have := (limits ha s).1
  have := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr rj) (Int.natCast_nonneg g.a)
  omega

end Squares.Grid
