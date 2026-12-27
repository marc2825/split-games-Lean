import ShortTest

/-! Sharpness families in Proposition 8.2. -/
namespace Audit.Digit
variable {g : Game} {b q : ℕ}

/-- An explicit game with a second rule and a threshold
    at the least cost. -/
def twoRules (b s j t : ℕ) (hb : 2 ≤ b) (hs : 1 ≤ s) (hj : 2 ≤ j)
    (ht : s < t) : Game where
  rule k c := (k = b ∧ c = s) ∨ (k = j ∧ c = t)
  A := s
  s := s
  d := b
  D := min (b*s+s) (j*s+t)
  valid := by
    intro k c w
    rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  least := .inl ⟨rfl,rfl⟩
  first := by intro k w; omega
  play := le_rfl
  attains := by
    rcases Nat.le_total (j*s+t) (b*s+s) with l|l
    · exact ⟨j,t,.inr ⟨rfl,rfl⟩,by omega⟩
    · exact ⟨b,s,.inl ⟨rfl,rfl⟩,by omega⟩

/-- The last tested term is exactly the first discrepancy. -/
def SharpAt (g : Game) (b q : ℕ) :=
  Physical g ∧ Bounded g ∧ MaxArity g b ∧ MaxPeriod g q ∧
  Agrees g b q (cutoff b g.s q) ∧
  g.mover (cutoff b g.s q) ≠ color b g.s q (cutoff b g.s q)

/-- Failure of one arithmetic test locates the discrepancy once the
    preceding terms have been certified. -/
theorem sharpAt (phys : Physical g) (finite : Bounded g)
    (mb : MaxArity g b) (mq : MaxPeriod g q)
    (a : Agrees g b q (cutoff b g.s q)) (bad : ¬ Four g b q) : SharpAt g b q := by
  refine ⟨phys,finite,mb,mq,a,fun e => bad ?_⟩
  apply (sharpPrefix mb mq).2.mp
  apply (sharpPrefix mb mq).1.mp
  apply shortTest mb mq phys
  intro i hi
  by_cases h : i = cutoff b g.s q
  · rwa [h]
  exact a i (by omega)

/-- For b=2,3 the two costs 2 and b+2 first disagree at q−1. -/
theorem sharpSmall (hb : 2 ≤ b) (up : b ≤ 3) (s : g.s = 2)
    (rules : ∀ k c, g.rule k c ↔ (k = b ∧ c = 2) ∨ (k = b ∧ c = b+2))
    (eq : q = 2*b+3) : SharpAt g b q := by
  have low := (rules b 2).mpr (.inl ⟨rfl,rfl⟩)
  have high := (rules b (b+2)).mpr (.inr ⟨rfl,rfl⟩)
  have phys : Physical g := by intro k c r; have := (rules k c).mp r; omega
  have finite : Bounded g := ⟨b+2,by intro k c r; have := (rules k c).mp r; omega⟩
  have mb : MaxArity g b := ⟨⟨_,low⟩,by intro k c r; have := (rules k c).mp r; omega⟩
  have mq : MaxPeriod g q := by
    refine ⟨?_,_,_,high,by rw [s]; simp; omega⟩
    intro k c r
    have := (rules _ _).mp r
    rw [s]; simp; omega
  have gap : Gap g q := by
    refine ⟨by omega,?_,?_⟩
    · intro x l u
      by_cases h : x < b+2
      · exact ⟨_,_,low,by omega,by rw [s]; simp; omega⟩
      exact ⟨_,_,high,by omega,by rw [s]; simp; omega⟩
    · rintro ⟨k,c,r,_,u⟩
      exact Nat.not_le_of_lt (mq.1 _ _ r) u
  have z : ZeroTest g q := by
    intro k c r
    have h := mq.1 _ _ r
    rw [Nat.mod_eq_of_lt (by omega : c < q)]
    exact ⟨(g.valid _ _ r).2.2.1,h⟩
  apply sharpAt phys finite mb mq
  · rw [cutoff,if_pos up]
    apply beforeCut hb gap z 0
    · have := Nat.mul_le_mul_right q (show 1 ≤ b by omega)
      rw [Nat.one_mul] at this; omega
    · intro k c r
      have := (rules _ _).mp r
      rw [s]; omega
    · intros; omega
    · intros; omega
    · intros; omega
  · intro h
    have d := h.2.2.1 _ _ low
    rw [s] at d; omega

/-- For b≥4 add the rule (b−2,2s) to (b,s), where s=b−1. -/
theorem sharpLarge (hb : 4 ≤ b) (s : g.s = b-1)
    (rules : ∀ k c, g.rule k c ↔ (k = b ∧ c = g.s) ∨ (k = b-2 ∧ c = 2*g.s))
    (eq : q = b*g.s) : SharpAt g b q := by
  have low := (rules b g.s).mpr (.inl ⟨rfl,rfl⟩)
  have high := (rules (b-2) (2*g.s)).mpr (.inr ⟨rfl,rfl⟩)
  have phys : Physical g := by intro k c r; have := (rules k c).mp r; omega
  have finite : Bounded g := ⟨b+2*g.s,by intro k c r; have := (rules k c).mp r; omega⟩
  have mb : MaxArity g b := ⟨⟨_,low⟩,by intro k c r; have := (rules k c).mp r; omega⟩
  have e : b*(g.s-1)+b = q := by
    rw [← Nat.mul_succ,show (g.s-1).succ = g.s by omega,eq]
  have sub (x : ℕ) : (b-2)*x+2*x = b*x := by
    rw [← Nat.add_mul,show b-2+2 = b by omega]
  have mq : MaxPeriod g q := by
    refine ⟨?_,b,g.s,low,by omega⟩
    intro k c r
    have := sub (g.s-1)
    rcases (rules _ _).mp r with ⟨h,l⟩|⟨h,l⟩ <;> rw [h,l] <;> omega
  have sq : g.s < q := by have := mq.1 _ _ low; omega
  have gap : Gap g q := by
    refine ⟨sq,fun x l u => ⟨_,_,low,l,by omega⟩,?_⟩
    rintro ⟨k,c,r,_,u⟩
    exact Nat.not_le_of_lt (mq.1 _ _ r) u
  have z : ZeroTest g q := by
    intro k c r
    have h := mq.1 _ _ r
    rw [Nat.mod_eq_of_lt (by omega : c < q)]
    exact ⟨(g.valid _ _ r).2.2.1,h⟩
  have endB : (b-1)*q+q = b*q := by rw [← Nat.succ_mul,show (b-1).succ = b by omega]
  have endQ : b*(q-1)+b = b*q := by rw [← Nat.mul_succ,show (q-1).succ = q by omega]
  apply sharpAt phys finite mb mq
  · rw [cutoff,if_neg (by omega : ¬b ≤ 3)]
    apply beforeCut (by omega) gap z ((b-1)*q) (by omega)
    · intro k c r
      have := sub g.s
      rcases (rules _ _).mp r with ⟨h,l⟩|⟨h,l⟩ <;> rw [h,l] <;> omega
    · intro k c r
      have := sub g.s
      have := sub q
      rcases (rules _ _).mp r with ⟨h,l⟩|⟨h,l⟩ <;> rw [h,l,Nat.mul_add] <;> omega
    · intro x lt _ pos
      by_contra hn
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show (b-1)*q ≤ x by omega)
      rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by omega : r < q)] at pos
      omega
    · intro x l u
      exact ⟨_,_,low,by unfold J; omega⟩
  · intro h
    have := h.2.1 _ _ high
    omega

/-- Proposition 8.2, sharpness for every base. The witnesses are actual
    finite physical games, with the required maximum arity and period. -/
theorem physicalSharp (b : ℕ) (hb : 2 ≤ b) : ∃ g q, SharpAt g b q := by
  by_cases small : b ≤ 3
  · let g := twoRules b 2 b (b+2) hb (by omega) hb (by omega)
    exact ⟨g,_,sharpSmall hb small rfl (fun _ _ => Iff.rfl) rfl⟩
  have h : 4 ≤ b := by omega
  let g := twoRules b (b-1) (b-2) (2*(b-1)) hb (by omega) (by omega) (by omega)
  exact ⟨g,_,sharpLarge h rfl (fun _ _ => Iff.rfl) rfl⟩

end Audit.Digit
