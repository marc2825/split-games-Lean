import SecondPoint

/-! First-row sums and a gap for q = 1, Section 4. -/
namespace Squares
open Audit Audit.Greedy

/-- Allowed counts and the residual interval after subtracting q(g−a).
    The upper endpoint uses equation (4.2). -/
def Slice (a k q y : ℤ) :=
  ∃ j b w : ℤ, 0 ≤ j ∧ j ≤ k ∧ 0 ≤ b ∧ b ≤ k-j ∧ 0 ≤ w ∧ w ≤ k-j ∧ q = b+w ∧
    (k+2*w)*a+j*(3*a-1) ≤ y ∧ y ≤ k*(4*a-1)-(2*(k-j-w)+b)*a+b

variable {a k q y r : ℤ}

/-- Slices add by adding the three counts and the two offsets. -/
theorem addSlice {l s z : ℤ} (p : Slice a k q y) (v : Slice a l s z) :
    Slice a (k+l) (q+s) (y+z) := by
  obtain ⟨i,b,w,_,_,_,_,_,_,_,f,h⟩ := p
  obtain ⟨j,c,u,_,_,_,_,_,_,_,t,g⟩ := v
  refine ⟨i+j,b+c,w+u,by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_,?_⟩
  · linarith only [f,t]
  · linarith only [h,g]

/-- Each point of the first row determines a singleton slice. -/
theorem oneSlice {a p g d x : ℕ} (ha : 2 ≤ a) (hp : p = 4*a-1) (hd : d = g+a)
    (u : RowZero a p g d x) :
    ∃ q y, (x:ℤ) = q*((g:ℤ)-a)+y ∧ Slice a 1 q y := by
  rcases u with (i|e)|e|i|e
  · unfold Initial at i
    exact ⟨0,x,by ring,0,0,0,by norm_num; omega⟩
  · exact ⟨0,x,by ring,1,0,0,by norm_num; omega⟩
  · exact ⟨1,a,by rw [e]; ring,0,1,0,by norm_num; omega⟩
  · refine ⟨1,(x:ℤ)-(g-a:ℤ),by ring,0,0,1,?_⟩
    norm_num; omega
  · refine ⟨2,3*(a:ℤ),by rw [e,hd]; push_cast; ring,0,1,1,?_⟩
    norm_num; omega

/-- Every sum from V₀ admits the count representation. -/
theorem rowSums {a p g d k n : ℕ} (ha : 2 ≤ a) (hp : p = 4*a-1) (hd : d = g+a)
    (s : SumOf (RowZero a p g d) k n) :
    ∃ q y, (n:ℤ) = q*((g:ℤ)-a)+y ∧ Slice a k q y := by
  induction k generalizing n with
  | zero =>
    change n = 0 at s
    exact ⟨0,0,by simp [s],0,0,0,by simp⟩
  | succ k ih =>
    obtain ⟨x,z,rfl,w,v⟩ := s
    obtain ⟨i,b,l,u⟩ := oneSlice ha hp hd w
    obtain ⟨j,c,h,t⟩ := ih v
    refine ⟨j+i,c+b,?_,?_⟩
    · rw [Int.natCast_add,l,h]; ring
    · rw [Nat.cast_succ]; exact addSlice t u

/-- Bounds for every q and the forbidden interval for q = 1. -/
theorem sliceLimits (ha : 2 ≤ a) (s : Slice a k q y) :
    0 ≤ q ∧ k*a ≤ y ∧ y ≤ k*(4*a-1) ∧
    (q = 1 → y ≤ k*(4*a-1)-2*a ∨ k*(4*a-1)-a+1 ≤ y) := by
  obtain ⟨j,b,w,jl,_,bl,bu,wl,wu,e,l,u⟩ := s
  have h := mul_nonneg jl (show 0 ≤ 3*a-1 by omega)
  have t := mul_nonneg wl (show 0 ≤ a by omega)
  have z := mul_nonneg (show 0 ≤ k-j-w by omega) (show 0 ≤ a by omega)
  have v := mul_nonneg bl (show 0 ≤ a-1 by omega)
  refine ⟨by omega,by linarith only [l,h,t],by linarith only [u,z,v],?_⟩
  intro d
  by_cases m : k-j-w = 0
  · have ww : w = 1 := by omega
    right
    rw [show j = k-1 by omega,ww] at l
    linarith only [l]
  left
  have a1 := mul_le_mul_of_nonneg_right (show 1 ≤ k-j-w by omega) (show 0 ≤ a by omega)
  linarith only [u,v,a1]

end Squares
