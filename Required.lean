import RowSums

/-! The two witnesses forcing the required lengths, Proposition 4.1. -/
namespace Squares
open Audit Audit.Greedy
variable {K : ℕ → Prop} {t : ℕ} {a k q y g : ℤ}

/-- Neither of the two small offsets is attainable at q=2 by a length
    other than 5. Even length 5 fails for the smaller offset. -/
theorem smallSlice (ha : 2 ≤ a) (hk : 2 ≤ k) (ne : k ≠ 3)
    (alt : y = 3*a-1 ∨ y = 6*a-1) (s : Slice a k 2 y) :
    y = 6*a-1 ∧ k = 5 := by
  obtain ⟨j,b,w,jl,_,_,bu,wl,wu,e,l,u⟩ := s
  have c : k+2*w ≤ 5 := by
    by_contra h
    have r := mul_le_mul_of_nonneg_right (show 6 ≤ k+2*w by omega) (show 0 ≤ a by omega)
    have z := mul_nonneg jl (show 0 ≤ 3*a-1 by omega)
    omega
  have j0 : j = 0 := by
    by_contra h
    have r := mul_le_mul_of_nonneg_right (show 4 ≤ k+2*w by omega) (show 0 ≤ a by omega)
    have z := mul_le_mul_of_nonneg_right (show 1 ≤ j by omega) (show 0 ≤ 3*a-1 by omega)
    rw [one_mul] at z; omega
  subst j
  rw [zero_mul,add_zero] at l
  have v : y ≤ (2*k+2*w-b)*a-k+b := by linarith only [u]
  rcases (show (k = 2 ∧ w = 0 ∧ b = 2) ∨ (k = 2 ∧ w = 1 ∧ b = 1) ∨
      (k = 4 ∧ w = 0 ∧ b = 2) ∨ (k = 5 ∧ w = 0 ∧ b = 2) by omega) with
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    norm_num at l v <;> omega

/-- Either critical point forces q=2. At q=1 the preceding length
    is too small and the top length has the forbidden interval. -/
theorem critical (ha : 2 ≤ a) (f : Family K t) (ht : 4 ≤ t) (v : Len K k)
    (s : Slice a k q y)
    (alt : (g = G t a+2*a+1 ∧ q*(g-a)+y = 2*g+a-1) ∨
           (g = G t a ∧ q*(g-a)+y = 2*g+(4*a-1))) :
    g = G t a ∧ K 5 := by
  obtain ⟨kl,ne,ku⟩ := f.limits v
  obtain ⟨ql,l,u,gap⟩ := sliceLimits ha s
  have al : 0 ≤ a := by omega
  have pl : 0 ≤ 4*a-1 := by omega
  have kp := mul_le_mul_of_nonneg_right ku pl
  have tp := mul_le_mul_of_nonneg_right (show 4 ≤ (t:ℤ) by omega) pl
  have ka := mul_nonneg (show 0 ≤ k by omega) al
  rw [Seam.formula] at alt ⊢
  have gl : 0 ≤ g-a := by omega
  have q2 : q = 2 := by
    by_contra e
    by_cases big : 3 ≤ q
    · have := mul_le_mul_of_nonneg_right big gl
      omega
    by_cases zero : q = 0
    · rw [zero,zero_mul] at alt; omega
    have one : q = 1 := by omega
    rw [one,one_mul] at alt
    have kt : k = t := by
      by_contra h
      have z := mul_le_mul_of_nonneg_right (show k ≤ (t:ℤ)-1 by omega) pl
      rw [sub_mul,one_mul] at z; omega
    specialize gap one
    rw [kt] at gap
    omega
  subst q
  obtain ⟨y6,k5⟩ := smallSlice ha kl ne (by omega) s
  exact ⟨by omega,(lenNat 5).mp (by rw [k5] at v; exact v)⟩

namespace Grid
variable (g : Grid)

/-- An excluded point strictly before row one is a sum from V₀. -/
theorem firstExcluded (law : Law K g.a g.Accept) {n : ℕ}
    (l : g.a ≤ n) (u : n < g.a+g.m) (h : ¬RowZero g.a g.p g.spot g.d n) :
    Excluded K (RowZero g.a g.p g.spot g.d) n := by
  have miss : Excluded K g.Accept n := by
    by_contra e
    exact h ((g.firstRow u).mp ((law _).mpr ⟨l,e⟩))
  obtain ⟨k,v,s⟩ := miss
  exact ⟨k,v,monoSum s fun _ a => (g.firstRow (by omega)).mp⟩

/-- The forbidden predecessor of g+D and the later point 2g+p force
    all the requirements of Proposition 4.1. -/
theorem required (f : Family K t) (law : Law K g.a g.Accept) :
    ¬ K (t-1) ∧ (g.spot:ℤ) = G t g.a ∧ K 5 ∧ 7 ≤ t := by
  have bd := g.ordered
  obtain ⟨p,_,d,_,_,m⟩ := g.shape f law
  have four := (g.noThree f.valid law f.three).2
  have t4 := f.cap 4 four
  have gt := g.second f law
  unfold edge at gt
  have aux {n : ℕ} (l : g.a ≤ n) (u : n < g.a+g.m)
      (no : ¬RowZero g.a g.p g.spot g.d n)
      (alt : ((g.spot:ℤ) = G t g.a+2*g.a+1 ∧ (n:ℤ) = 2*(g.spot:ℤ)+g.a-1) ∨
        ((g.spot:ℤ) = G t g.a ∧ (n:ℤ) = 2*(g.spot:ℤ)+(4*(g.a:ℤ)-1))) :
      (g.spot:ℤ) = G t g.a ∧ K 5 := by
    obtain ⟨k,v,s⟩ := g.firstExcluded law l u no
    obtain ⟨q,y,e,h⟩ := rowSums g.ha p (by omega) s
    exact critical (by omega) f t4 ⟨k,v,rfl⟩ h (by rwa [← e])
  split at gt
  · have h := aux (n:=2*g.spot+g.a-1) (by omega) (by omega)
      (by unfold RowZero Block Initial; omega) (.inl ⟨gt,by omega⟩)
    omega
  · rename_i no
    have five := (aux (n:=2*g.spot+g.p) (by omega) (by omega)
      (by unfold RowZero Block Initial; omega) (.inr ⟨gt,by omega⟩)).2
    have t5 := f.cap 5 five
    exact ⟨no,gt,five,by
      by_contra z
      rcases (show t-1 = 4 ∨ t-1 = 5 by omega) with e|e
      · exact no (e.symm ▸ four)
      · exact no (e.symm ▸ five)⟩

end Grid
end Squares
