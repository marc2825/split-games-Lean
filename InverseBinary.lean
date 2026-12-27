import Supply

/-! The exceptional period two, including inactive rules and the exact
    power of two dividing the successor of the heap size. -/
namespace Audit.Digit
variable {g : Game} {b k c p : ℕ}

/-- The three requirements in Theorem 4.2(b). -/
def BinaryTest (g : Game) :=
  g.rule 2 1 ∧ ∀ k c, g.rule k c → c%2 = 1 ∧ (k%2 = 0 → c = k-1)

/-- At period two the least cost is one and the zero test is oddness. -/
theorem twoZero (gap : Gap g 2) :
    g.s = 1 ∧ (ZeroTest g 2 ↔ ∀ k c, g.rule k c → c%2 = 1) := by
  have := gap.1
  have := g.basic
  have e : g.s = 1 := by omega
  refine ⟨e,?_⟩
  unfold ZeroTest
  simp only [e,Nat.sub_self,Nat.mul_zero,Nat.add_zero]
  exact ⟨fun a k c r => by have := a k c r; omega,
    fun a k c r => by rw [a k c r]; decide⟩

/-- On single-position positive blocks there is only one possible carry equation. -/
theorem twoCarry : Carry 1 2 k c p ↔ p*2+1 = k+c := by
  constructor
  · rintro ⟨r,l,u,d⟩
    simp only [J, Nat.mul_one, show 2-1 = 1 by decide] at d
    omega
  · intro e
    exact ⟨1,by decide,by decide,by simp [J,e]⟩

/-- Odd costs leave only even arities active. -/
theorem activeEven (odd : c%2 = 1) (car : Carry 1 2 k c p) : k%2 = 0 := by
  have := twoCarry.mp car
  omega

/-- For an even arity with odd cost the unique carry is safe exactly at cost k−1. -/
theorem twoCost (hk : 2 ≤ k) (odd : c%2 = 1) (ev : k%2 = 0) :
    (∀ p, Carry 1 2 k c p → Safe 2 k p) ↔ c = k-1 := by
  constructor
  · intro all
    have h := (safeEven hk ev).mp (all ((k+c)/2) (twoCarry.mpr (by omega)))
    omega
  · intro e p h
    have := twoCarry.mp h
    exact (safeEven hk ev).mpr (by omega)

/-- The first and last coverage witnesses rule out a larger base even
    though some rules have no carry. -/
theorem twoBase (finite : Bounded g) (gap : Gap g 2) (hb : 2 ≤ b)
    (f : g.IsF (color b g.s 2)) : g.rule 2 1 ∧ b = 2 := by
  have s := (twoZero gap).1
  have odd := (twoZero gap).2.mp ((zeroIff gap b).mp (zeroLaw f))
  obtain ⟨k,c,r,d⟩ := earlyCover hb f (Nat.le_refl 1) hb
    (by omega : g.s ≤ 1) (by decide : 1 < 2)
  have := g.valid k c r
  rw [s] at d
  simp only [J,Nat.mul_one] at d
  have pair : g.rule 2 1 := by rwa [show 2 = k by omega,show 1 = c by omega]
  refine ⟨pair,?_⟩
  by_contra hn
  have bl : 3 ≤ b := by omega
  have safe := rulesNecessary hb f
  have car : Carry g.s 2 2 1 1 := by rw [s,twoCarry]
  have b3 := safeArity bl (by decide : 2 ≤ 2) (safe _ _ _ pair car)
  have cap : ∀ k c p, g.rule k c → Carry g.s 2 k c p → k ≤ b ∧ (k = b → p < b) := by
    intro a v p w t
    rcases (safeLargeBase bl (g.valid _ _ w).1).mp (safe _ _ _ w t) with
      ⟨e,l,u⟩|⟨e,_⟩ <;> omega
  obtain ⟨a,w,t⟩ := lastCover hb finite f cap (by omega : g.s ≤ 1) (by decide)
  have q : Carry 1 2 b a (b-1) := ⟨1,by decide,by decide,by rwa [s] at t⟩
  have ev := activeEven (odd _ _ w) q
  omega

/-- Theorem 4.2(b) at any specified base. -/
theorem inverseTwo (finite : Bounded g) (gap : Gap g 2) (hb : 2 ≤ b) :
    g.mover = color b g.s 2 ↔ b = 2 ∧ BinaryTest g := by
  obtain ⟨s,odd⟩ := twoZero gap
  constructor
  · intro eq
    have f := Game.moverUnique.mpr eq
    obtain ⟨pair,e⟩ := twoBase finite gap hb f
    subst b
    have test := odd.mp ((zeroIff gap 2).mp (zeroLaw f))
    refine ⟨rfl,pair,fun k c w => ⟨test _ _ w,fun ev => ?_⟩⟩
    apply (twoCost (g.valid _ _ w).1 (test _ _ w) ev).mp
    intro p hp
    exact rulesNecessary (by decide) f k c p w (by rwa [s])
  · rintro ⟨rfl,pair,tests⟩
    have z := odd.mpr (fun k c w => (tests k c w).1)
    have safe : SafeRules g 2 2 := by
      intro k c p w hp
      rw [s] at hp
      obtain ⟨co,ck⟩ := tests k c w
      have ev := activeEven co hp
      exact (twoCost (g.valid _ _ w).1 co ev).mpr (ck ev) p hp
    have cover : Coverage g 2 2 := by
      constructor
      · intro j r jl ju l u
        exact ⟨2,1,pair,by rw [s,show r = 1 by omega,show j = 1 by omega]; unfold J; decide⟩
      · intro r l u
        exact ⟨1,pair,by rw [s,show r = 1 by omega]; unfold J; decide⟩
    exact digitSufficient (by decide) gap z safe cover (.inl rfl)

/-- The existential statement of Theorem 4.2(b). -/
theorem inverseTwoIff (finite : Bounded g) (gap : Gap g 2) :
    Representable g ↔ BinaryTest g := by
  rw [atGap gap]
  constructor
  · rintro ⟨b,hb,eq⟩
    exact ((inverseTwo finite gap hb).mp eq).2
  · exact fun t => ⟨2,by decide,(inverseTwo finite gap (by decide)).mpr ⟨rfl,t⟩⟩

/-- The exponent is exact: x+1 is a power of two times an odd number. -/
theorem twoValuation (x : ℕ) :
    ∃ u, x+1 = 2^(color 2 1 2 x)*(2*u+1) := by
  by_cases z : x%2 < 1
  · rw [colorZero.mpr z]
    exact ⟨x/2,by rw [Nat.pow_zero,Nat.one_mul]; omega⟩
  let h := run 2 (x/2)
  have v : color 2 1 2 x = h+1 := colorPos.mpr ⟨by omega,rfl⟩
  have d := (baseTwo h _).mp ((runEq (b:=2) (j:=x/2) (by decide)).mp (rfl : run 2 (x/2) = h))
  let u := x/2 / 2^(h+1)
  have eq : 2^(h+1)*u + (2^h-1) = x/2 := by
    rw [← d]; exact Nat.div_add_mod _ _
  have pos : 0 < 2^h := Nat.pow_pos (by decide)
  refine ⟨u,?_⟩
  rw [v,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 2]
  have e : 2^(h+1) = 2^h*2 := Nat.pow_succ _ _
  omega

/-- The canonical mex value is v₂(x+1) under the binary rule test. -/
theorem moverValuation (finite : Bounded g) (gap : Gap g 2) (t : BinaryTest g) (x : ℕ) :
    ∃ u, x+1 = 2^(g.mover x)*(2*u+1) := by
  rw [(inverseTwo finite gap (by decide : 2 ≤ 2)).mpr ⟨rfl,t⟩,(twoZero gap).1]
  exact twoValuation x

/-- A finite rule set always has a first gap, strictly beyond the least cost. -/
theorem gapExists (finite : Bounded g) : ∃ q, Gap g q := by
  classical
  obtain ⟨m,hm⟩ := finite
  have ex : ∃ x, g.s ≤ x ∧ ¬Terminal g x := by
    refine ⟨g.s+m+m*(g.s-1)+1,by omega,?_⟩
    rintro ⟨k,c,w,_,hi⟩
    obtain ⟨a,d⟩ := hm k c w
    have := Nat.mul_le_mul_right (g.s-1) a
    omega
  obtain ⟨lo,no⟩ := Nat.find_spec ex
  have ne : g.s ≠ Nat.find ex := by
    intro eq
    exact no ⟨g.d,g.s,g.least,by omega,by omega⟩
  refine ⟨Nat.find ex,by omega,?_,no⟩
  intro x l u
  by_contra hn
  exact Nat.find_min ex u ⟨l,hn⟩

/-- Existence of a maximum arity follows from the same finite bound. -/
theorem maxExists (finite : Bounded g) : ∃ b, MaxArity g b := by
  classical
  obtain ⟨m,hm⟩ := finite
  have ex : ∃ x, ∀ k c, g.rule k c → k ≤ x := ⟨m,fun k c w => (hm k c w).1⟩
  have cap := Nat.find_spec ex
  refine ⟨Nat.find ex,?_,cap⟩
  by_contra hn
  have := cap _ _ g.least
  have := g.basic
  apply Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)
  intro k c r
  have ne : k ≠ Nat.find ex := by rintro rfl; exact hn ⟨c,r⟩
  have := cap k c r
  omega

end Audit.Digit
