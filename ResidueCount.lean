import Distinct

/-! Count by a relation giving a bijection with an initial interval of integers. -/
namespace Squares.Grid

/-- The graph R pairs indices 0,…,N−1 with exactly the points in S.
    The last conjunct gives uniqueness in both directions. -/
def Counted (S : ℤ → Prop) (N : ℤ) :=
  ∃ R : ℤ → ℤ → Prop,
    (∀ j, (0 ≤ j ∧ j < N) ↔ ∃ x, R j x) ∧
    (∀ x, S x ↔ ∃ j, R j x) ∧
    ∀ j k x y, R j x → R k y → (j = k ↔ x = y)

variable (g : Grid)
def residues (z : ℤ) := ∃ r : ℕ, squareResidues g.a g.m g.d g.h r ∧ z = r
def numbered (j z : ℤ) := ∃ x s w, g.Triple x s w ∧
  j = 2*(x*g.a+s)+w ∧ z = g.point x s w%(g.P:ℤ)

/-- Enumerating the triples uses all and only the first 2a² indices. -/
theorem indices (j : ℤ) :
    (0 ≤ j ∧ j < 2*(g.a:ℤ)^2) ↔ ∃ z, g.numbered j z := by
  have ha := g.ha
  have pos : 0 < (g.a:ℤ) := by omega
  rw [pow_two]
  constructor
  · rintro ⟨l,u⟩
    let x := j/2/(g.a:ℤ)
    let s := j/2%(g.a:ℤ)
    have xn : 0 ≤ x := Int.ediv_nonneg (by omega) pos.le
    have xl : x < (g.a:ℤ) := (Int.ediv_lt_iff_lt_mul pos).mpr (by omega)
    have eq : x*g.a+s = j/2 := by unfold x s; rw [mul_comm,Int.ediv_add_emod]
    exact ⟨_,x,s,j%2,⟨xn,xl,Int.emod_nonneg _ pos.ne',Int.emod_lt_of_pos _ pos,
      by omega,by omega⟩,by omega,rfl⟩
  · rintro ⟨_,x,s,w,⟨l,u,sl,su,wl,wu⟩,rfl,_⟩
    have h := mul_le_mul_of_nonneg_right (show x+1 ≤ (g.a:ℤ) by omega) pos.le
    rw [add_mul,one_mul] at h
    have := mul_nonneg l pos.le; omega

/-- The two squares yield exactly 2a² distinct residues. -/
theorem residueCount : Counted g.residues (2*(g.a:ℤ)^2) := by
  refine ⟨g.numbered,g.indices,?_,?_⟩
  · intro z
    constructor
    · rintro ⟨r,⟨x,s,w,xl,xu,sl,su,wl,wu,t⟩,rfl⟩
      exact ⟨_,x,s,w,⟨xl,xu,sl,su,wl,wu⟩,rfl,t.symm⟩
    · rintro ⟨_,x,s,w,⟨xl,xu,sl,su,wl,wu⟩,_,rfl⟩
      have pp : (0:ℤ) < g.P := by
        have := g.origin (i:=0) le_rfl (by have := g.bounds; omega); omega
      have a := (Int.toNat_of_nonneg
        (Int.emod_nonneg (g.point x s w) (ne_of_gt pp))).symm
      exact ⟨_,⟨x,s,w,xl,xu,sl,su,wl,wu,a⟩,a⟩
  · rintro _ _ _ _ ⟨x,s,w,h,rfl,rfl⟩ ⟨y,t,v,p,rfl,rfl⟩
    constructor
    · intro u
      unfold Triple at h p
      have b : x = y := by
        rcases lt_trichotomy x y with l|l|l
        · have m := mul_le_mul_of_nonneg_right (show x+1 ≤ y by omega) (Int.natCast_nonneg g.a)
          rw [add_mul,one_mul] at m; omega
        · exact l
        · have m := mul_le_mul_of_nonneg_right (show y+1 ≤ x by omega) (Int.natCast_nonneg g.a)
          rw [add_mul,one_mul] at m; omega
      subst y
      rw [show s = t by omega,show w = v by omega]
    · intro u
      obtain ⟨rfl,rfl,rfl⟩ := g.distinct h p u
      rfl

end Squares.Grid
