import TagSums

/-! The exact tag coverage test, S Lemma 2.5. -/
namespace Squares.Grid
open Audit
variable (g : Grid) {k n : ℕ} {i e : ℤ}

def beta (k j b w c : ℤ) :=
  (k-1)*g.a+j*g.C+b*g.h+w*g.d-c*g.m

/-- Membership in the union of tag intervals at a fixed length and row.
    The translation count is called w to distinguish it from the spacing H. -/
def Tag (k i e : ℤ) :=
  ∃ j b w c : ℤ, 0 ≤ j ∧ j ≤ k ∧ 0 ≤ b ∧ b ≤ k-j ∧ 0 ≤ w ∧ w ≤ k-j ∧
    0 ≤ c ∧ c < k ∧ 0 ≤ i-c ∧ i-c ≤ (k-j)*g.L ∧
    ((b = 0 ∧ g.beta k j b w c ≤ e ∧ e ≤ g.beta k j b w c+(k-j)*g.L-i+c) ∨
    (0 < b ∧ g.beta k j b w c+b*g.L-i+c ≤ e ∧ e ≤ g.beta k j b w c+(k-j)*g.L))

/-- The carry into the row has to lie between zero and k−1. -/
theorem carryRange {k j b w c r y : ℤ} (hk : 1 ≤ k)
    (el : 0 ≤ e) (eu : e < g.m) (dat : g.Data k j b w r y)
    (eq : e = g.beta k j b w c+y) : 0 ≤ c ∧ c < k := by
  have bd := g.bounds
  have l : g.L = g.a-1 := rfl
  obtain ⟨jl,ju,bl,bu,wl,wu,_,_,yl,yu,_⟩ := dat
  let z := (k-1)*g.a+j*g.C+b*g.h+w*g.d+y
  have zz : c*g.m+e = z := by unfold beta at eq; unfold z; omega
  have z0 : 0 ≤ z := by
    have := mul_nonneg (show 0 ≤ k-1 by omega) (Int.natCast_nonneg g.a)
    have := mul_nonneg jl (show 0 ≤ g.C by omega)
    have := mul_nonneg bl (Int.natCast_nonneg g.h)
    have := mul_nonneg wl (Int.natCast_nonneg g.d)
    unfold z; omega
  have zu : z < k*g.m := by
    have u := mul_le_mul_of_nonneg_right bu (Int.natCast_nonneg g.h)
    have v := mul_le_mul_of_nonneg_right wu (Int.natCast_nonneg g.d)
    have s := mul_le_mul_of_nonneg_left
      (show g.C ≤ (g.h:ℤ)+g.d+g.L by omega) jl
    have t := mul_lt_mul_of_pos_left
      (show (g.a:ℤ)+g.h+g.d+g.L < g.m by omega) (by omega : 0 < k)
    unfold z
    linarith only [u,v,s,t,yu,Int.natCast_nonneg g.a]
  constructor
  · by_contra neg
    have a := mul_le_mul_of_nonneg_right (show c ≤ -1 by omega) (Int.natCast_nonneg g.m)
    rw [neg_one_mul] at a; omega
  · by_contra big
    have := mul_le_mul_of_nonneg_right (show k ≤ c by omega) (Int.natCast_nonneg g.m)
    omega

/-- For every length and point of the first period, actual sum membership
    is equivalent to the explicit tag test. -/
theorem tagIff (hk : 1 ≤ k) (eq : (n:ℤ) = g.a+i*g.m+e)
    (iu : i ≤ g.L) (el : 0 ≤ e) (eu : e < g.m) (nu : n < g.a+g.P) :
    SumOf g.Accept k n ↔ g.Tag k i e := by
  constructor
  · intro s
    obtain ⟨j,b,w,r,y,dat,t⟩ := g.fromSum nu s
    have E : e = g.beta k j b w (i-r)+y := by
      unfold value at t; unfold beta
      linarith only [eq,t]
    obtain ⟨cl,cu⟩ := g.carryRange (by omega) el eu dat E
    unfold Data at dat
    refine ⟨j,b,w,i-r,?_⟩
    omega
  · rintro ⟨j,b,w,c,jl,ju,bl,bu,wl,wu,cl,cu,rl,ru,interval⟩
    let y := e-g.beta k j b w c
    have dat : g.Data k j b w (i-c) y := by
      refine ⟨jl,ju,bl,bu,wl,wu,rl,ru,?_⟩
      unfold y
      rcases interval with ⟨rfl,_,_⟩|⟨bp,_,_⟩
      · rw [zero_mul]; omega
      · have L0 : 0 ≤ g.L := by have := g.bounds; omega
        have h := mul_le_mul_of_nonneg_right (show 1 ≤ b by omega) L0
        rw [one_mul] at h; omega
    obtain ⟨z,sz,t⟩ := g.fill dat (by omega)
    have same : (z:ℤ) = n := by
      unfold value y beta at t
      linarith only [t,eq]
    rwa [show n = z by omega]

end Squares.Grid
