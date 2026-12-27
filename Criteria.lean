import Tags

/-! Combine the modular and ordinary tests of Section 2. -/
namespace Squares.Grid
open Audit.Greedy
variable (g : Grid)

/-- Each first-period displacement can be divided into a row and offset. -/
theorem coords {x : ℤ} (l : 0 ≤ x) (u : x < g.P) :
    ∃ i e : ℤ, x = i*g.m+e ∧ 0 ≤ i ∧ i ≤ g.L ∧ 0 ≤ e ∧ e < g.m := by
  have := g.bounds
  have m : (0:ℤ) < g.m := by omega
  let i := x/(g.m:ℤ)
  let e := x%(g.m:ℤ)
  have eq : x = i*g.m+e := by
    unfold i e
    rw [mul_comm,Int.ediv_add_emod]
  have el : 0 ≤ e := Int.emod_nonneg _ (ne_of_gt m)
  refine ⟨i,e,eq,Int.ediv_nonneg l m.le,?_,el,Int.emod_lt_of_pos _ m⟩
  by_contra t
  have h := mul_le_mul_of_nonneg_right (show g.L+1 ≤ i by omega) m.le
  rw [add_mul,one_mul] at h
  rw [g.periodEq] at u; omega

/-- A collision witness with the search limits of Proposition 2.4 at ρ = 1. -/
def Within (k : ℤ) :=
  ∃ r u v, Fits g.a g.m g.d g.h k r u v ∧ |u| ≤ 2*k+1 ∧ |v| ≤ 3*k+1

/-- The finite box loses no modular collisions. -/
theorem withinIff {k : ℕ} (hk : 1 ≤ k) :
    ModCollision g.P (squareResidues g.a g.m g.d g.h) k ↔ g.Within k := by
  have bd := g.bounds
  have ha := g.ha
  unfold P
  rw [boxTest ha (by omega)]
  constructor
  · rintro ⟨r,u,v,f⟩
    have h := boxLimits (ρ:=1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) f
    simp only [Int.ediv_one] at h
    exact ⟨r,u,v,f,by omega,by omega⟩
  · rintro ⟨r,u,v,f,_⟩; exact ⟨r,u,v,f⟩

/-- Only the holes in admissible first-period rows need tags. -/
def Covered (K : ℕ → Prop) :=
  ∀ i e : ℤ, 0 ≤ i → i ≤ g.L → 0 ≤ e → e < g.m → i*g.m+e < g.P →
    ¬ g.Row i e → ∃ k, K k ∧ g.Tag k i e

/-- Section 2 in a single statement. For fixed admissible parameters
    the two tests characterize greedy equality. Both are finite for finite K. -/
theorem exactCriterion {K : ℕ → Prop} (valid : ∀ k, K k → 2 ≤ k) :
    Audit.Greedy.W K g.a = g.Accept ↔ (∀ k, K k → ¬ g.Within k) ∧ g.Covered K := by
  have bd := g.bounds
  unfold Accept
  rw [twoSquareCriterion g.ha (by omega) valid]
  constructor
  · rintro ⟨no,fill⟩
    refine ⟨fun k v f => no k v ((g.withinIff (by have := valid k v; omega)).mpr f),?_⟩
    intro i e il iu el eu top hole
    let n := (g.a+i*g.m+e : ℤ).toNat
    have := mul_nonneg il (Int.natCast_nonneg g.m)
    have eq : (n:ℤ) = g.a+i*g.m+e := Int.toNat_of_nonneg (by omega)
    have nu : n < g.a+g.P := by omega
    obtain ⟨k,v,s⟩ := fill n (by omega) nu (fun a => hole ((g.rowIff eq il iu el eu nu).mp a))
    exact ⟨k,v,(g.tagIff (by have := valid k v; omega) eq iu el eu nu).mp s⟩
  · rintro ⟨no,tags⟩
    refine ⟨fun k v f => no k v ((g.withinIff (by have := valid k v; omega)).mp f),?_⟩
    intro n nl nu hole
    change n < g.a+g.P at nu
    obtain ⟨i,e,t,il,iu,el,eu⟩ :=
      g.coords (x:=(n:ℤ)-g.a) (by omega) (by omega)
    have eq : (n:ℤ) = g.a+i*g.m+e := by omega
    obtain ⟨k,v,z⟩ := tags i e il iu el eu (by omega)
      (fun a => hole ((g.rowIff eq il iu el eu nu).mpr a))
    exact ⟨k,v,(g.tagIff (by have := valid k v; omega) eq iu el eu nu).mpr z⟩

end Squares.Grid
