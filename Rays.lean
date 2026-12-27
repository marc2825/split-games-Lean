import PartB
import ThirdBranch

/-! The third spacing has no upper threshold constraint, Proposition 8.1. -/
namespace Squares
variable {K : ℕ → Prop} {t a b : ℕ}

/-- The structural requirements (8.1), with the maximum and the omission
    of 3 recorded in the Family field. -/
structure Third (K : ℕ → Prop) (t : ℕ) : Prop extends Family K t where
  two : K 2
  four : K 4
  five : K 5
  seven : K 7
  extra : K 6 ∨ K 8
  nine : ¬ K 9
  last : ¬ K (t-1)

/-- The third branch cannot occur below maximum length 10. -/
theorem Third.ten (f : Third K t) : 10 ≤ t := by
  have := f.cap 7 f.seven
  have h : t ≠ 9 := fun e => f.nine (e ▸ f.top)
  have x : t ≠ 8 := fun e => f.last (by rw [e]; exact f.seven)
  rcases f.extra with u|u
  · have : t ≠ 7 := fun e => f.last (by rw [e]; exact u)
    omega
  · have := f.cap 8 u; omega

/-- Membership on the third branch is equivalent to (8.1) and the gaps. -/
theorem thirdIff (f : Family K t) (ha : 2 ≤ a) :
    (Choice K 7 (-1) ∧ Member K a) ↔ Third K t ∧ Gaps K a := by
  have test (n : ℕ) (v : K n) :
      Test 7 (-1) n a ↔ (n:ℤ) = 3 ∨ (n:ℤ) = 9 :=
    thirdBranchTest (by omega) (by have := f.valid n v; omega)
  constructor
  · rintro ⟨p,w⟩
    obtain ⟨r,c⟩ := (classification f p ha).mp w
    obtain ⟨no,g⟩ := checksIff.mp c
    have z : K 7 ∧ (K 6 ∨ K 8) := by
      rcases p with h|h|h
      · omega
      · omega
      · exact h.2.2
    exact ⟨⟨f,r.two,r.four,r.five,z.1,z.2,
      fun v => no 9 v ((test 9 v).mpr (.inr rfl)),r.last⟩,g⟩
  · rintro ⟨s,g⟩
    have p : Choice K 7 (-1) := .inr (.inr ⟨rfl,rfl,s.seven,s.extra⟩)
    refine ⟨p,(classification f p ha).mpr
      ⟨⟨f,s.two,s.four,s.five,by have := s.ten; omega,s.last,p⟩,checksIff.mpr ⟨?_,g⟩⟩⟩
    intro k v h
    rcases (test k v).mp h with u|u
    · exact f.three ((show k = 3 by omega) ▸ v)
    · exact s.nine ((show k = 9 by omega) ▸ v)

/-- Each single gap inequality persists at larger thresholds. -/
theorem gapMono {i j : ℕ} (hi : 5 ≤ i) (ab : a ≤ b)
    (w : (j:ℤ)*a ≤ edge K a i) : (j:ℤ)*b ≤ edge K b i := by
  have move (s c : ℤ) (pos : 0 < c) (u : c ≤ s*a) : c ≤ s*b := by
    have sp : 0 ≤ s := by
      by_contra h
      have := mul_nonpos_of_nonpos_of_nonneg (show s ≤ 0 by omega) (Int.natCast_nonneg a)
      omega
    exact u.trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr ab) sp)
  unfold edge G at w ⊢
  split at w <;> rename_i e
  · rw [if_pos e]
    have q := move (4*(i:ℤ)-4-j) (i-2) (by omega) (by linarith only [w])
    linarith only [q]
  · rw [if_neg e]
    have q := move (4*(i:ℤ)-6-j) (i-1) (by omega) (by linarith only [w])
    linarith only [q]

/-- On the third branch a nonempty threshold set is an infinite ray. -/
theorem thirdRay (f : Family K t) (p : Choice K 7 (-1)) (w : ∃ n, Member K n) :
    ∃ a₀, 2 ≤ a₀ ∧ ∀ n, Member K n ↔ a₀ ≤ n := by
  classical
  have v := Nat.find_spec w
  have ha : 2 ≤ Nat.find w := by
    obtain ⟨g,l,_⟩ := v; rw [← l]; exact g.ha
  obtain ⟨s,g⟩ := (thirdIff f ha).mp ⟨p,v⟩
  refine ⟨Nat.find w,ha,fun n => ⟨Nat.find_min' w,?_⟩⟩
  intro le
  exact ((thirdIff f (by omega : 2 ≤ n)).mpr ⟨s,fun i j h l => gapMono l le (g i j h l)⟩).2

end Squares
