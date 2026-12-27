import Starts

/-! A bijective count of linear and cyclic runs. -/
namespace Squares.Grid
variable (g : Grid) {i j k e : ℤ}

/-- Four labels per full row, then one for each exceptional point. -/
def Label (j i e : ℤ) :=
  0 ≤ i ∧ ((i < g.L ∧
    ((j = 4*i ∧ e = 0) ∨ (j = 4*i+1 ∧ e = g.h+(g.L-i)) ∨
     (j = 4*i+2 ∧ e = g.d) ∨ (j = 4*i+3 ∧ e = (g.h:ℤ)+g.d+(g.L-i)))) ∨
    (j = 4*g.L ∧ i = 0 ∧ e = g.C) ∨ (j = 4*g.L+1 ∧ i = g.L ∧ e = 0))

def runGraph (j x : ℤ) := ∃ i e, g.Label j i e ∧ x = i*g.m+e

/-- All labels denote legal first-period coordinates. -/
theorem legal (w : g.Label j i e) :
    0 ≤ i ∧ i ≤ g.L ∧ 0 ≤ e ∧ e < g.m ∧ i*g.m+e < g.P ∧ g.Left i e := by
  have bd := g.bounds
  have left : g.Left i e := by unfold Label at w; unfold Left; omega
  have il := w.1
  have iu : i ≤ g.L := by unfold Left at left; omega
  have top : i*g.m+e < g.P := by
    rw [g.periodEq]
    by_cases h : i = g.L
    · subst i; unfold Left at left; omega
    have t := mul_le_mul_of_nonneg_right (show i+1 ≤ g.L by omega) (Int.natCast_nonneg g.m)
    rw [add_mul,one_mul] at t; unfold Left at left; omega
  exact ⟨w.1,iu,by unfold Left at left; omega,by unfold Left at left; omega,top,left⟩

/-- The labels occupy an initial interval of length 4a−2. -/
theorem runIndices (j : ℤ) :
    (0 ≤ j ∧ j < 4*(g.a:ℤ)-2) ↔ ∃ x, g.runGraph j x := by
  have l : g.L = (g.a:ℤ)-1 := rfl
  have bd := g.bounds
  constructor
  · intro w
    by_cases b : j < 4*g.L
    · rcases (show j%4 = 0 ∨ j%4 = 1 ∨ j%4 = 2 ∨ j%4 = 3 by omega) with z|z|z|z
      · exact ⟨_,j/4,0,by unfold Label; omega,rfl⟩
      · exact ⟨_,j/4,g.h+(g.L-j/4),by unfold Label; omega,rfl⟩
      · exact ⟨_,j/4,g.d,by unfold Label; omega,rfl⟩
      · exact ⟨_,j/4,(g.h:ℤ)+g.d+(g.L-j/4),by unfold Label; omega,rfl⟩
    by_cases e : j = 4*g.L
    · exact ⟨_,0,g.C,by unfold Label; omega,rfl⟩
    exact ⟨_,g.L,0,by unfold Label; omega,rfl⟩
  · rintro ⟨_,i,e,w,_⟩; unfold Label at w; omega

/-- Equality of coordinates is equivalent to equality of labels. -/
theorem labelIff {t f : ℤ} (u : g.Label j i e) (v : g.Label k t f) :
    j = k ↔ i = t ∧ e = f := by
  have bd := g.bounds
  unfold Label at *
  constructor
  · rintro rfl; omega
  · rintro ⟨rfl,rfl⟩; omega

/-- Exactly 4a−2 runs, for either choice of boundary convention. -/
theorem runCount (cyclic : Bool) : Counted (g.Start cyclic) (4*(g.a:ℤ)-2) := by
  refine ⟨g.runGraph,g.runIndices,?_,?_⟩
  · intro x
    constructor
    · intro h
      obtain ⟨i,e,rfl,il,iu,el,eu⟩ := g.coords h.1 h.2.1
      have w := (g.startIff cyclic il iu el eu h.2.1).mp h
      rcases w with ⟨_,z|z|z|z⟩|⟨_,_⟩|⟨_,_⟩
      · exact ⟨4*i,i,e,by unfold Label; omega,rfl⟩
      · exact ⟨4*i+1,i,e,by unfold Label; omega,rfl⟩
      · exact ⟨4*i+2,i,e,by unfold Label; omega,rfl⟩
      · exact ⟨4*i+3,i,e,by unfold Label; omega,rfl⟩
      · exact ⟨4*g.L,i,e,by unfold Label; omega,rfl⟩
      · exact ⟨4*g.L+1,i,e,by unfold Label; omega,rfl⟩
    · rintro ⟨_,i,e,v,rfl⟩
      obtain ⟨il,iu,el,eu,top,w⟩ := g.legal v
      exact (g.startIff cyclic il iu el eu top).mpr w
  · rintro _ _ _ _ ⟨i,e,u,rfl⟩ ⟨t,f,v,rfl⟩
    rw [g.labelIff u v]
    obtain ⟨_,_,el,eu,_⟩ := g.legal u
    obtain ⟨_,_,fl,fu,_⟩ := g.legal v
    exact ⟨fun ⟨a,b⟩ => by rw [a,b],g.uniqueRow ⟨el,eu⟩ ⟨fl,fu⟩⟩

end Squares.Grid
