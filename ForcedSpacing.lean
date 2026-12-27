import AllHoles

/-! Recover the spacing without assuming the collision inequalities. -/
namespace Squares
open Audit Audit.Greedy
variable {K : ℕ → Prop} {t : ℕ} {m d : ℤ} {g : Grid}

/-- The endpoint test together with row-zero coverage determines the
    next greedy point, before we know whether the model is greedy. -/
theorem Model.nextOrigin (e : Model g t m d) (r : Layout K t m d) (b : Gaps K g.a) :
    nextPoint K (RowZero g.a g.p g.spot g.d) (g.spot+g.d) = g.a+g.m := by
  classical
  have bd := g.ordered
  have y := e.excludeM r
  have ex : ∃ n, g.spot+g.d < n ∧ ¬Excluded K (RowZero g.a g.p g.spot g.d) n :=
    ⟨g.a+g.m,by omega,y⟩
  unfold nextPoint; rw [dif_pos ex]
  refine Nat.le_antisymm (Nat.find_min' ex ⟨by omega,y⟩) ?_
  by_contra z
  obtain ⟨lo,no⟩ := Nat.find_spec ex
  have := e.row.2.2.1
  exact no ((e.uniformCoverage r b).2 _ (by omega) (by omega))

/-- Any greedy grid must have the coefficients of the indicated branch.
    Only conditions 1 and 2 enter the spacing argument. -/
theorem Grid.forcedSpacing (g : Grid) (law : Law K g.a g.Accept)
    (r : Layout K t m d) : Model g t m d := by
  have f := r.toFamily
  have s := (g.required f law).2.1
  obtain ⟨p,h,d,_⟩ := g.shape f law
  have b := g.necessaryGaps f law
  obtain ⟨z,a,e⟩ := modelExists r g.ha
  obtain ⟨sz,pz,dz,_⟩ := e.row
  have eqs : z.spot = g.spot := by rw [a] at sz; omega
  have eqp : z.p = g.p := by omega
  have eqd : z.d = g.d := by omega
  have v := e.nextOrigin r (by rwa [a])
  rw [a,eqp,eqs,eqd,(g.recovery f.valid law).2.2.2] at v
  have eqm : g.m = z.m := by omega
  exact ⟨by rw [eqm,e.em,a],by unfold D; omega,by unfold H; omega⟩

/-- With the prescribed coefficients, collision avoidance is exactly
    condition 3. Condition 1 excludes the extra length t−1. -/
theorem Model.clearIff (e : Model g t m d) (r : Layout K t m d) :
    (∀ k, K k → ¬ ModCollision g.P (squareResidues g.a g.m g.d g.h) k) ↔
    Clear K m d g.a := by
  have ha := g.ha
  have hh : 1 ≤ g.h := by have := g.bounds; omega
  have ht := r.far
  have w (k : ℕ) (v : K k) :
      ModCollision g.P (squareResidues g.a g.m g.d g.h) k ↔ Test m d k g.a := by
    have l := r.valid k v
    have u := r.cap k v
    have ne : (k:ℤ) ≠ t-1 := by
      intro z; exact r.last ((show k = t-1 by omega) ▸ v)
    unfold Grid.P
    rw [branchBridge ha hh e.em e.ed e.eh,
      collisionCriterion r.pick.numbers.1 (by omega) (by omega) k (by omega) (by omega),
      or_iff_right ne]
  exact ⟨fun h k v u => h k v ((w k v).mpr u),fun h k v u => h k v ((w k v).mp u)⟩

end Squares
