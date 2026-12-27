import SeamEnds

/-! A large allowed length forces a modular collision. -/
namespace Squares
open Audit Audit.Greedy

/-- Length sets under consideration in part (b), with their true maximum. -/
structure Family (K : ℕ → Prop) (t : ℕ) : Prop where
  valid : ∀ k, K k → 2 ≤ k
  three : ¬ K 3
  top : K t
  cap : ∀ k, K k → k ≤ t

/-- Express a length as a signed integer for the interval formulas. -/
def Len (K : ℕ → Prop) (k : ℤ) := ∃ n, K n ∧ (n:ℤ) = k

variable {K : ℕ → Prop} {t : ℕ}

/-- A signed integer lifting a natural length is allowed exactly when it is in K. -/
theorem lenNat (n : ℕ) : Len K n ↔ K n := by
  constructor
  · rintro ⟨k,h,e⟩; rwa [show n = k by omega]
  · exact fun h => ⟨n,h,rfl⟩

/-- Bounds and excluded length for the lifted predicate. -/
theorem Family.limits (f : Family K t) {k : ℤ} (h : Len K k) :
    2 ≤ k ∧ k ≠ 3 ∧ k ≤ t := by
  obtain ⟨n,w,rfl⟩ := h
  have := f.valid n w
  have := f.cap n w
  have : n ≠ 3 := fun e => f.three (e ▸ w)
  omega

/-- If ta > 2g+a, taking r=v=0 and rounding the winding up supplies
    a collision witness for the box test. -/
theorem largeBox {a m d h k : ℤ} (a2 : 2 ≤ a) (hh : 3*a+1 ≤ h)
    (hk : 2 ≤ k) (lt : 2*(h+2*a-1)+a < k*a) :
    ∃ r u v, Fits a m d h k r u v := by
  have hp : 0 < h := by omega
  let u := ((k-1)*a-1)/h+1
  have up : 0 ≤ u := by
    have w := mul_le_mul_of_nonneg_right (show 1 ≤ k-1 by omega) (show 0 ≤ a by omega)
    rw [one_mul] at w
    have := Int.ediv_nonneg (show 0 ≤ (k-1)*a-1 by omega) hp.le
    unfold u; omega
  have l : (k-1)*a ≤ u*h := by
    have z := (Int.ediv_lt_iff_lt_mul hp).mp (show ((k-1)*a-1)/h < u by unfold u; omega)
    omega
  have r : (u-1)*h < (k-1)*a := by
    have z := (Int.le_ediv_iff_mul_le hp).mp (show u-1 ≤ ((k-1)*a-1)/h by unfold u; omega)
    omega
  have key : h*h ≤ (h+2*a-1)*(h-a) := by
    have b := mul_le_mul_of_nonneg_right hh (show 0 ≤ a-1 by omega)
    have c := mul_nonneg (show 0 ≤ a-2 by omega) (show 0 ≤ a+1 by omega)
    linarith only [b,c]
  have wide : h ≤ (k-u)*(a-1) := by
    apply le_of_mul_le_mul_right _ hp
    have b := mul_lt_mul_of_pos_right r (show 0 < a-1 by omega)
    have c := mul_lt_mul_of_pos_right lt (show 0 < h-a by omega)
    have e := mul_nonneg (show 0 ≤ a-2 by omega)
      (mul_nonneg (show 0 ≤ k-1 by omega) (show 0 ≤ h-a by omega))
    linarith only [b,c,e,key]
  have uu := mul_nonneg up (show 0 ≤ a-1 by omega)
  refine ⟨0,u,0,by omega,by omega,?_⟩
  simp only [bs,bx,zero_mul,sub_zero,add_zero]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [l,r,wide,a2,uu]

namespace Grid
variable (g : Grid)

/-- Geometric identities forced by the first isolated point when 3 is absent. -/
theorem shape (f : Family K t) (law : Law K g.a g.Accept) :
    g.p = 4*g.a-1 ∧ (g.spot:ℤ) = g.h+2*(g.a:ℤ)-1 ∧
    (g.d:ℤ) = g.spot+(g.a:ℤ) ∧ 3*(g.a:ℤ)+1 ≤ g.h ∧ 5*(g.a:ℤ) ≤ g.spot ∧
    4*(g.spot:ℤ) < g.m := by
  have := (g.noThree f.valid law f.three).1
  have := g.bounds
  have := g.ha
  unfold p spot C L at *
  omega

/-- No allowed length can hit a residue of an accepted point. -/
theorem collisionFree (f : Family K t) (law : Law K g.a g.Accept) {k : ℕ} (v : K k) :
    ¬ ModCollision g.P (squareResidues g.a g.m g.d g.h) k := by
  have h := g.ha
  have eq := unique (by omega : 1 ≤ g.a) f.valid law
  have hh : 1 ≤ g.h := by have := g.bounds; omega
  exact ((twoSquareCriterion g.ha hh f.valid).mp eq).1 _ v

/-- Lemma 3.4. No allowed maximum can start above the second isolated point. -/
theorem upper (f : Family K t) (law : Law K g.a g.Accept) :
    (t:ℤ)*g.a ≤ g.spot := by
  have ha := g.ha
  have h := g.ordered
  obtain ⟨p,e,d,hl,gl,ml⟩ := g.shape f law
  have tt := f.valid t f.top
  by_contra big
  by_cases b : 2*(g.spot:ℤ)+g.a < (t:ℤ)*g.a
  · apply g.collisionFree f law f.top
    exact (boxTest ha (by omega : 1 ≤ g.h)).mpr
      (largeBox (by omega) hl (by omega) (by omega))
  have t3 : 3 ≤ (t:ℤ) := by
    by_contra c
    have := mul_le_mul_of_nonneg_right (show (t:ℤ) ≤ 2 by omega) (Int.natCast_nonneg g.a)
    omega
  have l := mul_le_mul_of_nonneg_left (show 2 ≤ (g.a:ℤ) by omega) (Int.natCast_nonneg t)
  have y : ((g.spot+g.d:ℕ):ℤ) ≤ G t g.a-1 := by
    rw [Seam.formula,Int.natCast_add]
    push_neg at big
    linarith only [big,l,d,gl]
  have z := (Seam.reachIff ha).mpr (Seam.main (by omega) t3 _ (by omega) y)
  have ok : g.Accept (g.spot+g.d) :=
    (g.firstRow (by omega)).mpr (.inr (.inr (.inr rfl)))
  apply ((law _).mp ok).2
  refine ⟨t,f.top,monoSum z ?_⟩
  intro n u w
  rw [← p] at w
  exact (g.firstRow (by omega)).mpr (.inl w)

end Grid
end Squares
