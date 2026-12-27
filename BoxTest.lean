import Residues

/-! The box test and the bounds for general row parameters, S Proposition 2.4. -/
namespace Squares
open Audit.Greedy

/-- The proposed difference coordinates of the box test. -/
def bx (a m d h k r u v : ℤ) := u*h-(k-1)*a-r*d-v*m
/-- The second difference coordinate from the same winding. -/
def bs (a m d h k r u v : ℤ) := bx a m d h k r u v + u*(a-1)+v

/-- Feasibility for a specified winding, row adjustment and copy count. -/
def Fits (a m d h k r u v : ℤ) :=
  -1 ≤ r ∧ r ≤ k ∧
  -(a-1) ≤ bx a m d h k r u v ∧ bx a m d h k r u v ≤ k*(a-1) ∧
  -(a-1) ≤ bs a m d h k r u v ∧ bs a m d h k r u v ≤ k*(a-1)

/-- Proposition 2.4, equivalence for arbitrary spacings and every length. -/
theorem boxTest {a m d h k : ℕ} (ha : 2 ≤ a) (hh : 1 ≤ h) :
    ModCollision (period a m h) (squareResidues a m d h) k ↔
      ∃ r u v : ℤ, Fits a m d h k r u v := by
  rw [residueIff ha hh]
  have A : 2 ≤ (a:ℤ) := by omega
  have pos := mul_nonneg (Int.natCast_nonneg k) (show 0 ≤ (a:ℤ)-1 by omega)
  constructor
  · rintro ⟨i,j,l,x,s,r,u,b,c,e⟩
    rw [inputsBounds A] at b c
    norm_num at b
    let v := (s-j)-(x-i)-u*(a-1)
    have ex : bx a m d h k (r-l) u v = x-i := by
      unfold total at e
      rw [Nat.cast_one] at e
      unfold bx v; linarith only [e]
    have es : bs a m d h k (r-l) u v = s-j := by unfold bs; rw [ex]; unfold v; ring
    refine ⟨r-l,u,v,by omega,by omega,?_⟩
    rw [ex,es]
    omega
  · rintro ⟨r,u,v,hr,rr,xl,xh,sl,sh⟩
    let x := bx a m d h k r u v
    let s := bs a m d h k r u v
    let i := max (-x) 0
    let j := max (-s) 0
    let l := max (-r) 0
    refine ⟨i,j,l,x+i,s+j,r+l,u,?_,?_,?_⟩
    · rw [inputsBounds A]; norm_num; unfold i j l x s; omega
    · rw [inputsBounds A]; unfold i j l x s; omega
    · unfold total s x bs bx
      rw [Nat.cast_one]; ring

/-- Convert a linear inequality with positive coefficient into the floor bound. -/
theorem floorLimit {x y z ρ m : ℤ} (hm : 0 < m) (hr : 0 < ρ)
    (e : x*m ≤ y*m+z) {k : ℤ} (l : ρ*z ≤ k*m) : x ≤ y+k/ρ := by
  have u := mul_le_mul_of_nonneg_left e (le_of_lt hr)
  have t : ((x-y)*ρ)*m ≤ k*m := by linarith only [u,l]
  have f := (Int.le_ediv_iff_mul_le hr).mpr (le_of_mul_le_mul_right t hm)
  omega

/-- An absolute bound after multiplication by a nonnegative factor. -/
theorem scaledAbs {u p z : ℤ} (h : -z ≤ u*p ∧ u*p ≤ z) : |u| * p ≤ z := by
  by_cases e : 0 ≤ u
  · rw [abs_of_nonneg e]; exact h.2
  rw [abs_of_neg (by omega : u < 0),neg_mul]
  omega

/-- Two absolute-value inequalities give the two finite search limits. -/
theorem windingLimits {a m h k ρ x s y u v : ℤ} (ha : 2 ≤ a)
    (hm : 0 < m) (hh : 0 < h) (hk : 1 ≤ k) (hr : 1 ≤ ρ)
    (rh : ρ*h ≤ m) (ry : ρ*|y| ≤ k*m)
    (sx : |s-x| ≤ (k+1)*(a-1))
    (e : u*((a-1)*m+h) = (s-x)*m+y) (f : v*m = u*h-y) :
    |u| ≤ k+1+k/ρ ∧ |v| ≤ (k+1+k/ρ+k)/ρ := by
  let p := (a-1)*m+h
  have mp : m ≤ p := by
    unfold p
    have := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ a-1 by omega) (le_of_lt hm)
    linarith
  have pp : 0 < p := by omega
  have kp : 0 ≤ k := by omega
  have rp : 0 < ρ := by omega
  have a1 : |u| * p ≤ (k+1)*p+|y| := by
    have e1 : u*p = (s-x)*m+y := e
    apply scaledAbs
    rw [e1]
    obtain ⟨lo,hi⟩ := abs_le.mp sx
    have l := mul_le_mul_of_nonneg_right lo (le_of_lt hm)
    have r := mul_le_mul_of_nonneg_right hi (le_of_lt hm)
    have g := mul_nonneg (show 0 ≤ k+1 by omega) (le_of_lt hh)
    have b := le_abs_self y
    have c := neg_le_abs y
    unfold p
    constructor <;> linarith only [l,r,g,b,c]
  have upper := floorLimit pp rp a1 (ry.trans (mul_le_mul_of_nonneg_left mp kp))
  have a2 : |v| * m ≤ |u| * h+|y| := by
    apply scaledAbs
    rw [f]
    have t := mul_le_mul_of_nonneg_right (le_abs_self u) (le_of_lt hh)
    have d := mul_le_mul_of_nonneg_right (neg_le_abs u) (le_of_lt hh)
    rw [neg_mul] at d
    have := le_abs_self y
    have := neg_le_abs y
    omega
  refine ⟨upper,(Int.le_ediv_iff_mul_le rp).mpr ?_⟩
  apply le_of_mul_le_mul_right _ hm
  have p1 := mul_le_mul_of_nonneg_left a2 (le_of_lt rp)
  have p2 := mul_le_mul_of_nonneg_left rh (abs_nonneg u)
  have p3 := mul_le_mul_of_nonneg_right upper (le_of_lt hm)
  linarith only [p1,p2,p3,ry]

/-- Proposition 2.4, bounds for every feasible triple and every qualifying ρ. -/
theorem boxLimits {a m d h k r u v ρ : ℤ}
    (ha : 2 ≤ a) (hd : 0 < d) (hh : 0 < h) (hk : 1 ≤ k)
    (hr : 1 ≤ ρ) (rd : ρ*(d+2*a) ≤ m) (rh : ρ*h ≤ m)
    (w : Fits a m d h k r u v) :
    |u| ≤ k+1+k/ρ ∧ |v| ≤ (k+1+k/ρ+k)/ρ := by
  let x := bx a m d h k r u v
  let s := bs a m d h k r u v
  let y := (k-1)*a+x+r*d
  have rp : 0 < ρ := by omega
  have mp : 0 < m := lt_of_lt_of_le (mul_pos rp hh) rh
  obtain ⟨l,t,xl,xu,sl,su⟩ := w
  have sx : |s-x| ≤ (k+1)*(a-1) := by
    rw [abs_le]; unfold s x; constructor <;> linarith only [xl,xu,sl,su]
  have yy : |y| ≤ k*(d+2*a) := by
    have r1 := mul_le_mul_of_nonneg_right l (le_of_lt hd)
    have r2 := mul_le_mul_of_nonneg_right t (le_of_lt hd)
    have e := mul_le_mul_of_nonneg_right hk (le_of_lt hd)
    have z := mul_le_mul_of_nonneg_right hk (show 0 ≤ a by omega)
    rw [abs_le]; unfold y x
    constructor <;> linarith only [r1,r2,e,z,ha,hk,xl,xu]
  have ry : ρ*|y| ≤ k*m := by
    have a1 := mul_le_mul_of_nonneg_left yy (le_of_lt rp)
    have a2 := mul_le_mul_of_nonneg_left rd (show 0 ≤ k by omega)
    linarith only [a1,a2]
  apply windingLimits ha mp hh hk hr rh ry sx
  · unfold y s x bs bx; ring
  · unfold y x bx; ring

end Squares
