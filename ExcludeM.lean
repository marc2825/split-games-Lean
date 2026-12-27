import Layout

/-! Exclusion of a+M from the sumsets of row zero, Proposition 4.2. -/
namespace Squares
open Audit Audit.Greedy
variable {K : ℕ → Prop} {t : ℕ} {m d a k : ℤ}

/-- The starting offset at the proposed spacing lies beyond every
    feasible slice with q=m. -/
theorem missingSlice (p : Choice K m d) (ha : 2 ≤ a) (v : Len K k) :
    ¬ Slice a k m ((m+d+1)*a+1) := by
  rintro ⟨j,b,w,jl,_,bl,bu,wl,_,e,l,u⟩
  have bd := p.numbers
  have pos : 0 ≤ a := by omega
  have c : k+2*w ≤ m+d+1 := by
    by_contra h
    have r := mul_le_mul_of_nonneg_right (show m+d+2 ≤ k+2*w by omega) pos
    have z := mul_nonneg jl (show 0 ≤ 3*a-1 by omega)
    linarith only [r,z,l,ha]
  have j0 : j = 0 := by
    by_contra h
    have r := mul_le_mul_of_nonneg_right (show m+1 ≤ k+2*w by omega) pos
    have z := mul_le_mul_of_nonneg_right (show 1 ≤ j by omega) (show 0 ≤ 3*a-1 by omega)
    have t0 := mul_le_mul_of_nonneg_right (show d ≤ 1 by omega) pos
    linarith only [r,z,l,ha,t0]
  subst j
  have small : 2*k+2*w-b ≤ m+d+1 := by
    obtain ⟨n,h,rfl⟩ := v
    rcases p with ⟨rfl,rfl,no⟩|⟨rfl,rfl,_,r,s⟩|⟨rfl,rfl,_⟩
    · have : n ≠ 7 := fun e => no (e ▸ h)
      omega
    · have : n ≠ 6 := fun e => r (e ▸ h)
      have : n ≠ 8 := fun e => s (e ▸ h)
      omega
    · omega
  have := mul_le_mul_of_nonneg_right small pos
  linarith only [this,u,bu]

/-- For any representation of the proposed next row origin, comparing
    successive translates forces q=m, which the slice bound rules out. -/
theorem spacingGap (r : Layout K t m d) (ha : 2 ≤ a) (v : Len K k)
    {q y : ℤ} (h : a+M m d t a = q*(G t a-a)+y) (s : Slice a k q y) : False := by
  obtain ⟨l,_,u⟩ := r.toFamily.limits v
  have bd := r.pick.numbers
  have g := (r.sizes ha).1
  have pos : 0 ≤ a := by omega
  have z := mul_le_mul_of_nonneg_right u (show 0 ≤ 4*a-1 by omega)
  obtain ⟨_,lo,hi,_⟩ := sliceLimits ha s
  have xl : 0 ≤ k*a := mul_nonneg (by omega) pos
  have gp : 0 ≤ G t a-a := by omega
  unfold M at h
  rcases lt_trichotomy q m with lq|eq|gq
  · have b := mul_le_mul_of_nonneg_right (show q+1 ≤ m by omega) gp
    have c := mul_le_mul_of_nonneg_right (show 6 ≤ m+d by omega) pos
    linarith only [b,c,h,hi,z,Seam.formula a t]
  · subst q
    have w : y = (m+d+1)*a+1 := by linarith only [h]
    exact missingSlice r.pick ha v (w ▸ s)
  · have b := mul_le_mul_of_nonneg_right (show m+1 ≤ q by omega) gp
    have c := mul_le_mul_of_nonneg_right (show m+d ≤ 7 by omega) pos
    linarith only [b,c,h,lo,xl,g,ha]

/-- Proposition 4.2 for the first row of the admissible model. -/
theorem Model.excludeM {g : Grid} (e : Model g t m d) (r : Layout K t m d) :
    ¬ Excluded K (RowZero g.a g.p g.spot g.d) (g.a+g.m) := by
  rintro ⟨k,v,s⟩
  obtain ⟨gs,hp,hd,_⟩ := e.row
  obtain ⟨q,y,h,u⟩ := rowSums g.ha hp hd s
  rw [Int.natCast_add,e.em,gs] at h
  exact spacingGap r (by have := g.ha; omega) ⟨k,v,rfl⟩ h u

end Squares
