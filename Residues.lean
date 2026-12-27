import Periodic
import Squares

/-! Bridging the canonical residues in Lemma 2.3 and signed lattice sums
    in Proposition 2.4. No injectivity or separation assumption is used. -/
namespace Squares
open Audit Audit.Greedy
variable {a m d h k : ℕ} {x s r : ℤ}

/-- Signed sum of k representatives with coordinate sums x,s,r. -/
def total (a m d : ℕ) (k : ℕ) (x s r : ℤ) :=
  (k:ℤ)*a+(s-x)*m+x+r*d

/-- The signed value is additive when removing a point. -/
theorem totalStep (a m d k : ℕ) (x s r i j u : ℤ) :
    total a m d (k+1) x s r =
      total a m d 1 i j u + total a m d k (x-i) (s-j) (r-u) := by
  unfold total; push_cast; ring

/-- Extract the sum of coordinates underlying a sum of canonical residues. -/
theorem unlift {y : ℕ} (w : SumOf (fun z => z < period a m h ∧ squareResidues a m d h z) k y) :
    ∃ x s r, Inputs a k x s r ∧
      total a m d k x s r % (period a m h : ℤ) = (y:ℤ) % (period a m h : ℤ) := by
  induction k generalizing y with
  | zero =>
    have e : y = 0 := w
    exact ⟨0,0,0,⟨rfl,rfl,rfl⟩,by simp [total,e]⟩
  | succ k ih =>
    obtain ⟨z,v,rfl,⟨l,i,j,u,il,iu,jl,ju,ul,uu,e⟩,tail⟩ := w
    obtain ⟨x,s,r,ins,eq⟩ := ih tail
    have f : total a m d 1 i j u % (period a m h : ℤ) = z := by simpa [total] using e
    refine ⟨x+i,s+j,r+u,⟨i,j,u,⟨il,by omega⟩,⟨jl,by omega⟩,⟨ul,uu⟩,by simpa⟩,?_⟩
    rw [totalStep a m d k _ _ _ i j u,add_sub_cancel_right,add_sub_cancel_right,
      add_sub_cancel_right,Int.natCast_add,Int.add_emod,f,eq,Int.add_emod (z:ℤ) v,
      Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ z) (by omega : (z:ℤ) < period a m h)]

/-- Realize coordinate sums by a sum of canonical residues. -/
theorem liftInputs (pos : 0 < period a m h) (w : Inputs a k x s r) (d : ℕ) :
    ∃ y, SumOf (fun z => z < period a m h ∧ squareResidues a m d h z) k y ∧
      total a m d k x s r % (period a m h : ℤ) = (y:ℤ) % (period a m h : ℤ) := by
  induction k generalizing x s r with
  | zero =>
    obtain ⟨rfl,rfl,rfl⟩ := w
    exact ⟨0,rfl,by simp [total]⟩
  | succ k ih =>
    obtain ⟨i,j,u,⟨il,iu⟩,⟨jl,ju⟩,⟨ul,uu⟩,t⟩ := w
    obtain ⟨y,sy,ey⟩ := ih t
    let z := total a m d 1 i j u % (period a m h : ℤ)
    have zl : 0 ≤ z := Int.emod_nonneg _ (by omega)
    have zu : z < (period a m h : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have ez := Int.toNat_of_nonneg zl
    have hz : squareResidues a m d h z.toNat :=
      ⟨i,j,u,il,by omega,jl,by omega,ul,uu,by simpa [z,total] using ez.symm⟩
    refine ⟨_,⟨z.toNat,y,rfl,⟨by omega,hz⟩,sy⟩,?_⟩
    rw [totalStep a m d k _ _ _ i j u,Int.natCast_add,ez,Int.add_emod,ey,
      Int.add_emod z y,Int.emod_eq_of_lt zl zu]

/-- Signed collision before substituting the parameters of a row branch. -/
def Signed (a m d h : ℕ) (k : ℕ) : Prop :=
  ∃ i j l x s r u : ℤ, Inputs a 1 i j l ∧ Inputs a k x s r ∧
    total a m d k x s r - total a m d 1 i j l = u*((a-1:ℤ)*m+h)

/-- Canonical residue sums and signed collisions express exactly the same test. -/
theorem residueIff (ha : 2 ≤ a) (hh : 1 ≤ h) :
    ModCollision (period a m h) (squareResidues a m d h) k ↔ Signed a m d h k := by
  have pos : 0 < period a m h := by unfold period; omega
  have per : (period a m h : ℤ) = ((a:ℤ)-1)*m+h := by
    unfold period; push_cast [Nat.cast_sub (by omega : 1 ≤ a)]; rfl
  have H : 2 ≤ (a:ℤ) := by omega
  constructor
  · rintro ⟨y,w,i,j,l,il,iu,jl,ju,ll,lu,e⟩
    obtain ⟨x,s,r,t,v⟩ := unlift w
    have pt : total a m d 1 i j l % (period a m h : ℤ) =
        (y:ℤ) % (period a m h : ℤ) := by simpa [total,Int.natCast_mod] using e
    obtain ⟨u,z⟩ := Int.dvd_of_emod_eq_zero
      (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (v.trans pt.symm))
    refine ⟨i,j,l,x,s,r,u,?_,t,by rw [← per,mul_comm u]; exact z⟩
    rw [inputsBounds H]; norm_num; omega
  · rintro ⟨i,j,l,x,s,r,u,p,t,e⟩
    obtain ⟨y,w,v⟩ := liftInputs pos t d
    rw [← per,mul_comm u] at e
    have eq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd
      (show (period a m h : ℤ) ∣ total a m d k x s r - total a m d 1 i j l from ⟨u,e⟩))
    rw [inputsBounds H] at p
    norm_num at p
    refine ⟨y,w,i,j,l,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
    simpa [total,Int.natCast_mod] using eq.symm.trans v

/-- Substitute any parameters agreeing with the closed branch functions.
    This relates the definitions used in Lemma 2.3 and Proposition 6.1. -/
theorem branchBridge {m₀ d₀ t : ℤ} (ha : 2 ≤ a) (hh : 1 ≤ h)
    (em : (m:ℤ) = M m₀ d₀ t a) (ed : (d:ℤ) = D t a) (eh : (h:ℤ) = H t a) :
    ModCollision (period a m h) (squareResidues a m d h) k ↔ Collision m₀ d₀ t a k := by
  rw [residueIff ha hh]
  simp only [Signed,total,em,ed,eh,Nat.cast_one,one_mul,Collision]

end Squares
