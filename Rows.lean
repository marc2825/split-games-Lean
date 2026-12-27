import BoxTest

/-! Admissible two-square parameters and a normal form for first-period points. -/
namespace Squares

/-- Admissibility with the signed difference C = D−H. -/
structure Grid where
  a : ℕ
  m : ℕ
  d : ℕ
  h : ℕ
  ha : 2 ≤ a
  left : (a:ℤ)-1+2 ≤ (d:ℤ)-h
  right : (d:ℤ)-h+2 ≤ h
  large : 2*((h:ℤ)+d+(a-1:ℤ)) < m

namespace Grid
variable (g : Grid)
def L := (g.a:ℤ)-1
def C := (g.d:ℤ)-g.h
def P := period g.a g.m g.h
def Accept := V g.a g.m g.d g.h

/-- Consequences of admissibility, including validity of ρ = 1 in Proposition 2.4. -/
theorem bounds : 1 ≤ g.L ∧ g.L+2 ≤ g.C ∧ g.C+2 ≤ g.h ∧
    (g.d:ℤ) = g.C+g.h ∧ 2*((g.h:ℤ)+g.d+g.L) < g.m ∧
    (g.d:ℤ)+2*g.a ≤ g.m ∧ (g.h:ℤ) ≤ g.m ∧ 0 < (g.h:ℤ) := by
  have := g.ha
  have := g.left
  have := g.right
  have := g.large
  unfold L C
  omega

/-- Period formula without truncated subtraction. -/
theorem periodEq : (g.P:ℤ) = g.L*g.m+g.h := by
  have := g.ha
  unfold P period L
  push_cast [Nat.cast_sub (by omega : 1 ≤ g.a)]
  rfl

/-- An ordinary point in a row. The bits b and w select the upper
    diagonal and the translated square, respectively. -/
def Tile (i b w y : ℤ) :=
  0 ≤ i ∧ i ≤ g.L ∧ (b = 0 ∨ b = 1) ∧ (w = 0 ∨ w = 1) ∧
  0 ≤ y ∧ y ≤ g.L ∧ (b = 0 → y+i ≤ g.L) ∧ (b = 1 → g.L ≤ y+i)

def Atom (n : ℤ) :=
  n = g.a+g.C ∨ ∃ i b w y, g.Tile i b w y ∧
    n = g.a+i*g.m+b*g.h+w*g.d+y

/-- Shifting a signed representative by an integral number of periods
    preserves membership once the threshold is respected. -/
theorem insert {n : ℕ} (lo : g.a ≤ n) (x s w t : ℤ)
    (hx : 0 ≤ x ∧ x ≤ g.L) (hs : 0 ≤ s ∧ s ≤ g.L) (hw : 0 ≤ w ∧ w ≤ 1)
    (e : (g.a:ℤ)+(s-x)*g.m+x+w*g.d = n+t*g.P) : g.Accept n := by
  refine ⟨lo,x,s,w,hx.1,?_,hs.1,?_,hw.1,hw.2,?_⟩
  · unfold L at hx; omega
  · unfold L at hs; omega
  unfold P at e
  rw [e,Int.add_mul_emod_self_right,Int.natCast_mod]

/-- All normal-form points belong to V, including extra representatives
    on the last row used for the constructive coverage argument. -/
theorem acceptAtom {n : ℕ} (w : g.Atom n) : g.Accept n := by
  have bd := g.bounds
  rcases w with e|⟨i,b,v,y,⟨l,u,t,p,yl,yu,lo,hi⟩,e⟩
  · apply g.insert (by omega) 0 g.L 1 1 (by omega) (by omega) (by omega)
    rw [g.periodEq]
    linarith only [e,bd.2.2.2.1]
  have a : g.a ≤ n := by
    have := mul_nonneg l (Int.natCast_nonneg g.m)
    have := mul_nonneg (by omega : 0 ≤ b) (Int.natCast_nonneg g.h)
    have := mul_nonneg (by omega : 0 ≤ v) (Int.natCast_nonneg g.d)
    omega
  rcases t with rfl|rfl
  · apply g.insert a y (y+i) v 0 ⟨yl,yu⟩ (by omega) (by omega)
    linarith only [e]
  · apply g.insert a y (y+i-g.L) v (-1) ⟨yl,yu⟩ (by omega) (by omega)
    rw [g.periodEq]
    linarith only [e]

/-- Representatives in the same period and congruence class are equal. -/
theorem samePeriod {n z : ℤ} (nl : g.a ≤ n) (nu : n < (g.a:ℤ)+g.P)
    (zl : g.a ≤ z) (zu : z < (g.a:ℤ)+g.P)
    (e : z%(g.P:ℤ) = n%(g.P:ℤ)) : n = z := by
  obtain ⟨t,d⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e)
  have h : (0:ℤ) < g.P := by omega
  rcases lt_trichotomy t 0 with lt|zero|gt
  · have := mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) (le_of_lt h)
    omega
  · rw [zero,mul_zero] at d; omega
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ t by omega) (le_of_lt h)
    omega

/-- Every accepted point in the first period has a normal form. -/
theorem firstAtom {n : ℕ} (nu : n < g.a+g.P) (accept : g.Accept n) : g.Atom n := by
  obtain ⟨nl,x,s,v,xl,xu,sl,su,vl,vu,e⟩ := accept
  rw [Int.natCast_mod,← show g.P = period g.a g.m g.h from rfl] at e
  have shift (z : ℤ) : (z+g.P)%(g.P:ℤ) = z%(g.P:ℤ) := by
    simp
  have bd := g.bounds
  have xx : x ≤ g.L := by unfold L; omega
  have ss : s ≤ g.L := by unfold L; omega
  have mp : (0:ℤ) ≤ g.m := Int.natCast_nonneg _
  have vv : v = 0 ∨ v = 1 := by omega
  have vd : 0 ≤ v*g.d ∧ v*g.d ≤ (g.d:ℤ) := by
    rcases vv with rfl|rfl <;> simp
  have first := fun {z : ℤ} => g.samePeriod (n:=(n:ℤ)) (z:=z) (by omega) (by omega)
  have fit (i y : ℤ) (l : 0 ≤ i) (u : i < g.L) (yl : 0 ≤ y) (yu : y < g.m) :
      (g.a:ℤ) ≤ g.a+i*g.m+y ∧ g.a+i*g.m+y < (g.a:ℤ)+g.P := by
    have := mul_nonneg l mp
    have lim := mul_le_mul_of_nonneg_right (show i+1 ≤ g.L by omega) mp
    rw [add_mul,one_mul] at lim
    rw [g.periodEq]; omega
  by_cases neg : s < x
  · let i := g.L+s-x
    have il : 0 ≤ i := by unfold i; omega
    have iu : i < g.L := by unfold i; omega
    have interval := fit i (g.h+v*g.d+x) il iu (by omega) (by omega)
    have norm : (g.a:ℤ)+i*g.m+(g.h+v*g.d+x) =
        g.a+(s-x)*g.m+x+v*g.d+g.P := by rw [g.periodEq]; unfold i; ring
    have z := first interval.1 interval.2 (by rw [norm,shift]; exact e)
    exact .inr ⟨i,1,v,x,by unfold Tile i; omega,by linarith only [z]⟩
  by_cases top : s-x = g.L
  · have eq : x = 0 := by omega
    rw [top,eq] at e
    rcases vv with rfl|rfl
    · have a := mul_nonneg (show 0 ≤ g.L by omega) mp
      have z := first (z:=g.a+g.L*g.m) (by omega) (by rw [g.periodEq]; omega)
        (by simpa using e)
      exact .inr ⟨g.L,0,0,0,by unfold Tile; omega,by simpa using z⟩
    · have a := mul_nonneg (show 0 ≤ g.L by omega) mp
      have norm : (g.a:ℤ)+g.L*g.m+0+1*g.d = g.a+g.C+g.P := by
        rw [g.periodEq]; unfold C; ring
      rw [norm,shift] at e
      exact .inl (first (by omega) (by rw [g.periodEq]; omega) e)
  have v1 := fit (s-x) (v*g.d+x) (by omega) (by omega) (by omega) (by omega)
  have z := first v1.1 v1.2 (by rw [show (g.a:ℤ)+(s-x)*g.m+(v*g.d+x) =
    g.a+(s-x)*g.m+x+v*g.d by ring]; exact e)
  exact .inr ⟨s-x,0,v,x,by unfold Tile; omega,by linarith only [z]⟩

/-- Offset intervals of Lemma 2.1, with the two exceptional points. -/
def Row (i e : ℤ) :=
  (i < g.L ∧ ((0 ≤ e ∧ e ≤ g.L-i) ∨
    (g.h+(g.L-i) ≤ e ∧ e ≤ g.h+g.L) ∨
    (g.d ≤ e ∧ e ≤ g.d+(g.L-i)) ∨
    ((g.h:ℤ)+g.d+(g.L-i) ≤ e ∧ e ≤ (g.h:ℤ)+g.d+g.L))) ∨
    (i = 0 ∧ e = g.C) ∨ (i = g.L ∧ e = 0)

/-- Each offset below the row width determines its row uniquely. -/
theorem uniqueRow {i j x y : ℤ} (hx : 0 ≤ x ∧ x < g.m) (hy : 0 ≤ y ∧ y < g.m)
    (e : i*g.m+x = j*g.m+y) : i = j ∧ x = y := by
  have mp := Int.natCast_nonneg g.m
  rcases lt_trichotomy i j with t|t|t
  · have l := mul_le_mul_of_nonneg_right (by omega : i+1 ≤ j) mp
    rw [add_mul,one_mul] at l; omega
  · subst i; omega
  · have l := mul_le_mul_of_nonneg_right (by omega : j+1 ≤ i) mp
    rw [add_mul,one_mul] at l; omega

/-- Membership in a first-period row is exactly the stated union of intervals. -/
theorem rowIff {n : ℕ} {i e : ℤ} (eq : (n:ℤ) = g.a+i*g.m+e)
    (il : 0 ≤ i) (iu : i ≤ g.L) (el : 0 ≤ e) (eu : e < g.m) (nu : n < g.a+g.P) :
    g.Accept n ↔ g.Row i e := by
  have bd := g.bounds
  have top : i = g.L → e < (g.h:ℤ) := by
    intro w; rw [w] at eq; have := g.periodEq; omega
  constructor
  · intro w
    rcases g.firstAtom nu w with z|⟨j,b,v,y,t,d⟩
    · obtain ⟨a,c⟩ := g.uniqueRow (i:=i) (j:=0) ⟨el,eu⟩
        (show 0 ≤ g.C ∧ g.C < g.m by omega) (by rw [zero_mul]; omega)
      exact .inr (.inl ⟨a,c⟩)
    obtain ⟨_,_,bt,vt,yl,yu,lo,hi⟩ := t
    have p : 0 ≤ b*g.h+v*g.d+y ∧ b*g.h+v*g.d+y < g.m := by
      rcases bt with rfl|rfl <;> rcases vt with rfl|rfl <;>
        simp only [zero_mul,one_mul] <;> omega
    obtain ⟨a,c⟩ := g.uniqueRow (i:=i) (j:=j) ⟨el,eu⟩ p (by omega)
    subst j
    unfold Row
    rcases bt with rfl|rfl <;> rcases vt with rfl|rfl <;>
      simp only [zero_mul,one_mul] at c <;> omega
  · intro w
    apply g.acceptAtom
    rcases w with ⟨_,u|u|u|u⟩|⟨z,x⟩|⟨z,x⟩
    · exact .inr ⟨i,0,0,e,by unfold Tile; omega,by simpa⟩
    · exact .inr ⟨i,1,0,e-g.h,by unfold Tile; omega,by simp only [one_mul,zero_mul]; omega⟩
    · exact .inr ⟨i,0,1,e-g.d,by unfold Tile; omega,by simp only [one_mul,zero_mul]; omega⟩
    · exact .inr ⟨i,1,1,e-g.h-g.d,by unfold Tile; omega,by simp only [one_mul]; omega⟩
    · exact .inl (by rw [z,zero_mul,x] at eq; omega)
    · exact .inr ⟨i,0,0,e,by unfold Tile; omega,by simpa⟩

/-- The four intervals are separated, and the exceptional offset C
    in row zero has a gap on each side. -/
theorem separated {i : ℤ} (lo : 0 ≤ i) (hi : i < g.L) :
    1 ≤ g.L-i ∧ g.L-i ≤ g.L ∧
    g.L-i+2 ≤ g.h+(g.L-i) ∧ g.h+g.L+2 ≤ g.d ∧
    g.d+(g.L-i)+2 ≤ (g.h:ℤ)+g.d+(g.L-i) ∧
    g.L+2 ≤ g.C ∧ g.C+2 ≤ g.h+g.L ∧ (g.h:ℤ)+g.d+g.L+2 ≤ g.m := by
  have := g.bounds
  omega

end Grid
end Squares
