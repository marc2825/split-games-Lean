import Rows

/-! Aggregate the coordinates of a sum of points. Conversely, distribute the
    row index to a single summand whenever the total index is at most L. -/
namespace Squares.Grid
open Audit
variable (g : Grid) {k n : ℕ} {j b w i y : ℤ}

/-- The counts of isolated, upper and translated points and the two sums
    of row indices and within-tile offsets. -/
def Data (k j b w i y : ℤ) :=
  0 ≤ j ∧ j ≤ k ∧ 0 ≤ b ∧ b ≤ k-j ∧ 0 ≤ w ∧ w ≤ k-j ∧
  0 ≤ i ∧ i ≤ (k-j)*g.L ∧ 0 ≤ y ∧ y ≤ (k-j)*g.L ∧
  b*g.L ≤ y+i ∧ (b = 0 → y+i ≤ (k-j)*g.L)

def value (k j b w i y : ℤ) :=
  k*g.a+j*g.C+b*g.h+w*g.d+i*g.m+y

/-- Every representation in the first period gives the aggregate bounds. -/
theorem fromSum (nu : n < g.a+g.P) (s : SumOf g.Accept k n) :
    ∃ j b w i y, g.Data k j b w i y ∧ (n:ℤ) = g.value k j b w i y := by
  induction k generalizing n with
  | zero =>
    change n = 0 at s
    exact ⟨0,0,0,0,0,by simp [Data],by simp [s,value]⟩
  | succ k ih =>
    obtain ⟨x,z,rfl,u,v⟩ := s
    obtain ⟨j,b,w,i,y,data,eq⟩ := ih (by omega) v
    rcases g.firstAtom (by omega) u with e|⟨r,t,p,q,tile,e⟩
    · refine ⟨j+1,b,w,i,y,?_,?_⟩
      · unfold Data at *
        rw [Nat.cast_succ,show (k:ℤ)+1-(j+1) = k-j by ring]
        omega
      · rw [Int.natCast_add,Nat.cast_succ,e,eq]; unfold value; ring
    refine ⟨j,b+t,w+p,i+r,y+q,?_,?_⟩
    · unfold Data at *
      obtain ⟨rl,ru,bt,pt,ql,qu,lo,hi⟩ := tile
      rw [Nat.cast_succ,show (k:ℤ)+1-j = k-j+1 by ring,add_mul,one_mul,add_mul]
      rcases bt with rfl|rfl <;> simp only [zero_mul,one_mul] <;> omega
    · rw [Int.natCast_add,Nat.cast_succ,e,eq]; unfold value; ring

/-- Integer coordinates with a genuine natural-number sum in V. -/
def Realized (k : ℕ) (z : ℤ) := ∃ n : ℕ, SumOf g.Accept k n ∧ (n:ℤ) = z

/-- Add one point to a realized sum, including the extra last-row representatives. -/
theorem cons {x z : ℤ} (a : g.Atom x) (t : g.Realized k z) :
    g.Realized (k+1) (x+z) := by
  have l : 0 ≤ x := by
    have := g.bounds
    rcases a with e|⟨i,b,w,y,⟨il,_,bt,wt,yl,_⟩,e⟩
    · omega
    have := mul_nonneg il (Int.natCast_nonneg g.m)
    have := mul_nonneg (show 0 ≤ b by omega) (Int.natCast_nonneg g.h)
    have := mul_nonneg (show 0 ≤ w by omega) (Int.natCast_nonneg g.d)
    omega
  obtain ⟨u,s,rfl⟩ := t
  have ax : g.Accept x.toNat := g.acceptAtom (by rw [Int.toNat_of_nonneg l]; exact a)
  exact ⟨x.toNat+u,⟨_,_,rfl,ax,s⟩,by rw [Int.natCast_add,Int.toNat_of_nonneg l]⟩

/-- Every admissible aggregate with i ≤ L is realized. Use one point
    for the whole row index and choose its translation bit independently. -/
theorem fill (dat : g.Data k j b w i y) (iu : i ≤ g.L) :
    g.Realized k (g.value k j b w i y) := by
  induction k generalizing j b w i y with
  | zero =>
    unfold Data at dat
    rw [Nat.cast_zero] at dat
    have j0 : j = 0 := by omega
    subst j
    simp only [sub_zero,zero_mul] at dat
    refine ⟨0,rfl,?_⟩
    simp [value,show b = 0 by omega,show w = 0 by omega,
      show i = 0 by omega,show y = 0 by omega]
  | succ k ih =>
    unfold Data at dat
    rw [Nat.cast_succ] at dat ⊢
    by_cases jp : 0 < j
    · rw [show g.value (k+1) j b w i y =
        (g.a+g.C)+g.value k (j-1) b w i y by unfold value; ring]
      apply g.cons (.inl rfl)
      apply ih _ iu
      unfold Data
      rw [show (k:ℤ)-(j-1) = k+1-j by ring]
      omega
    have j0 : j = 0 := by omega
    subst j
    simp only [sub_zero,add_mul,one_mul] at dat
    let v : ℤ := if 0 < w then 1 else 0
    have steps : (v = 0 ∨ v = 1) ∧ 0 ≤ w-v ∧ w-v ≤ k := by
      unfold v; split <;> omega
    have L0 : 0 ≤ g.L := by have := g.bounds; omega
    have K0 := mul_nonneg (Int.natCast_nonneg k) L0
    by_cases bz : b = 0
    · subst b
      let q := max 0 (y-(k:ℤ)*g.L)
      rw [show g.value (k+1) 0 0 w i y =
        (g.a+i*g.m+0*g.h+v*g.d+q)+g.value k 0 0 (w-v) 0 (y-q) by unfold value; ring]
      apply g.cons (.inr ⟨i,0,v,q,by unfold Tile q; omega,rfl⟩)
      apply ih _ L0
      simp only [Data,sub_zero,zero_mul]
      unfold q; omega
    have minY := mul_le_mul_of_nonneg_right (show 1 ≤ b by omega) L0
    rw [one_mul] at minY
    have cap := mul_le_mul_of_nonneg_right (show b-1 ≤ (k:ℤ) by omega) L0
    rw [sub_mul,one_mul] at cap
    let q := max (g.L-i) (y-(k:ℤ)*g.L)
    rw [show g.value (k+1) 0 b w i y =
      (g.a+i*g.m+1*g.h+v*g.d+q)+g.value k 0 (b-1) (w-v) 0 (y-q) by unfold value; ring]
    apply g.cons (.inr ⟨i,1,v,q,by unfold Tile q; omega,rfl⟩)
    apply ih _ L0
    simp only [Data,sub_zero,sub_mul,one_mul]
    unfold q; rw [max_def]; split <;> omega

end Squares.Grid
