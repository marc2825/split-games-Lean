import FixedArity

/-! Multiple arities without discards, Proposition 7.3(ii). -/
namespace Audit.Digit
variable {g : Game} {K : ℕ → Prop} {b m : ℕ}

/-- The minimum part size is m, with no discarded stones. -/
def Plain (g : Game) (K : ℕ → Prop) (m : ℕ) :=
  ∀ k c, g.rule k c ↔ K k ∧ c = (k-1)*m

def Pair (K : ℕ → Prop) (b : ℕ) := ∀ k, K k ↔ k = b-1 ∨ k = b
def EvenFamily (K : ℕ → Prop) := K 2 ∧ ∀ k, K k → k%2 = 0

/-- Adjacent arities have a common gap and maximum-endpoint period. -/
theorem pairPeriod (hm : 1 ≤ m) (rules : Plain g K m)
    (hb : 3 ≤ b) (pair : Pair K b) :
    let C := (b-1)*m
    let q := C+b*(g.s-1)+1
    g.s = (b-2)*m ∧ g.rule (b-1) g.s ∧ g.rule b C ∧
      MaxArity g b ∧ Gap g q ∧ MaxPeriod g q := by
  let C := (b-1)*m
  let q := C+b*(g.s-1)+1
  have cost : (b-1)*m = (b-2)*m+m := by
    rw [← Nat.succ_mul,show (b-2).succ = b-1 by omega]
  have high : g.rule b C := (rules _ _).mpr ⟨(pair _).mpr (.inr rfl),rfl⟩
  have low : g.rule (b-1) ((b-2)*m) :=
    (rules _ _).mpr ⟨(pair _).mpr (.inl rfl),by rw [show b-1-1 = b-2 by omega]⟩
  have shape : ∀ k c, g.rule k c →
      (k = b-1 ∧ c = (b-2)*m) ∨ (k = b ∧ c = C) := by
    intro k c w
    obtain ⟨v,e⟩ := (rules _ _).mp w
    rcases (pair k).mp v with rfl|rfl
    · rw [show b-1-1 = b-2 by omega] at e; exact .inl ⟨rfl,e⟩
    · exact .inr ⟨rfl,e⟩
  have s : g.s = (b-2)*m := by
    have := g.valid _ _ low
    have := shape _ _ g.least
    unfold C at this; omega
  rw [← s] at low
  have le : m ≤ g.s := by
    have := Nat.mul_le_mul_right m (show 1 ≤ b-2 by omega)
    rw [Nat.one_mul] at this; omega
  have e : C = g.s+m := by unfold C; omega
  have mq : MaxPeriod g q := by
    refine ⟨?_,b,C,high,rfl⟩
    intro k c w
    have := shape k c w
    have := Nat.mul_le_mul_right (g.s-1) (show k ≤ b by omega)
    unfold q; omega
  refine ⟨s,low,high,⟨⟨C,high⟩,fun k c w => by have := shape k c w; omega⟩,?_,mq⟩
  change Gap g q
  have sq : g.s < q := by unfold q; omega
  refine ⟨sq,?_,?_⟩
  · intro x l u
    by_cases p : x < C
    · have join := Nat.mul_le_mul_right (g.s-1) (show 1 ≤ b-1 by omega)
      rw [Nat.one_mul] at join
      exact ⟨_,_,low,l,by omega⟩
    · exact ⟨_,_,high,by omega,by unfold q at u; omega⟩
  · rintro ⟨k,c,w,_,u⟩
    exact Nat.not_le_of_lt (mq.1 _ _ w) u

/-- For a pair of adjacent arities a representation is possible exactly for m=1. -/
theorem pairIff (finite : Bounded g) (hm : 1 ≤ m) (rules : Plain g K m)
    (hb : 3 ≤ b) (pair : Pair K b) : Representable g ↔ m = 1 := by
  obtain ⟨s,low,high,mx,gap,mq⟩ := pairPeriod hm rules hb pair
  let q := (b-1)*m+b*(g.s-1)+1
  have sq : g.s < q := gap.1
  have lim := Nat.mul_le_mul_left (b-1) hm
  rw [Nat.mul_one] at lim
  have hq : 2 < q := by unfold q; omega
  have pred : (b-1)*g.s+g.s = b*g.s := by
    rw [← Nat.succ_mul,show (b-1).succ = b by omega]
  have basic := g.basic
  have e : b*(g.s-1)+b = b*g.s := by
    rw [← Nat.mul_succ,show (g.s-1).succ = g.s by omega]
  have d : 2 ≤ b := by omega
  constructor
  · intro represent
    have tests := (inverseLargeIff finite gap hq mx).mp represent
    have eq := (inverseLarge finite gap hq d).mpr ⟨mx,tests⟩
    have four := (sharpPrefix mx mq).2.mp ((sharpPrefix mx mq).1.mp eq)
    have := four.2.2.1 _ _ low
    by_contra bad
    have := Nat.mul_le_mul_left (b-1) (show 2 ≤ m by omega)
    omega
  · intro one
    refine ⟨b,g.s,q,d,basic.1,sq,fourSufficient d mx mq ?_⟩
    refine ⟨?_,fun k c w => (pair _).mp ((rules _ _).mp w).1,?_,_,high,lim⟩
    · intro x
      constructor
      · rintro ⟨k,c,w,l,u⟩
        have := g.valid _ _ w
        have := mq.1 _ _ w
        omega
      · exact fun t => gap.2.1 _ t.1 t.2
    · intro k c w
      have ar := (pair k).mp ((rules _ _).mp w).1
      have := g.valid _ _ w
      have := Nat.mul_le_mul_right g.s (show b-1 ≤ k by omega)
      unfold q
      rw [one,Nat.mul_one]
      omega

/-- In the all-even branch period two and the exact valuation both follow. -/
theorem evenPlain (rules : Plain g K 1) (ev : EvenFamily K) :
    Gap g 2 ∧ BinaryTest g := by
  have two : g.rule 2 1 := (rules _ _).mpr ⟨ev.1,rfl⟩
  have s : g.s = 1 := by have := g.basic; have := g.valid _ _ two; omega
  have costs : ∀ k c, g.rule k c → c%2 = 1 ∧ c = k-1 := by
    intro k c w
    obtain ⟨r,e⟩ := (rules _ _).mp w
    have := ev.2 _ r
    have := g.valid _ _ w
    rw [Nat.mul_one] at e; omega
  refine ⟨⟨by omega,?_,?_⟩,two,fun k c w => ⟨(costs _ _ w).1,fun _ => (costs _ _ w).2⟩⟩
  · intro x l u
    exact ⟨_,_,two,by omega,by omega⟩
  · rintro ⟨k,c,w,l,u⟩
    have := costs k c w
    rw [s,Nat.sub_self,Nat.mul_zero] at u; omega

/-- Proposition 7.3(ii). The two alternatives are inclusive. -/
theorem plainIff (finite : Bounded g) (hm : 1 ≤ m) (rules : Plain g K m)
    (multi : ∃ i j, K i ∧ K j ∧ i < j) :
    Representable g ↔ m = 1 ∧ ((∃ b, 3 ≤ b ∧ Pair K b) ∨ EvenFamily K) := by
  constructor
  · intro rep
    obtain ⟨q,gap⟩ := gapExists finite
    have := gap.1
    have := g.basic
    by_cases e : q = 2
    · subst q
      obtain ⟨two,all⟩ := (inverseTwoIff finite gap).mp rep
      obtain ⟨k2,one⟩ := (rules _ _).mp two
      have d : m = 1 := by simpa using one.symm
      refine ⟨d,.inr ⟨k2,?_⟩⟩
      intro k w
      have r := (rules k _).mpr ⟨w,rfl⟩
      have od := (all _ _ r).1
      rw [d,Nat.mul_one] at od; omega
    obtain ⟨b,mx⟩ := maxExists finite
    have ar := ((inverseLargeIff finite gap (by omega) mx).mp rep).2.1
    have cap : ∀ i, K i → 2 ≤ i ∧ (i = b-1 ∨ i = b) := by
      intro i w
      have r := (rules i _).mpr ⟨w,rfl⟩
      have := g.valid _ _ r
      rcases ar _ _ r with ⟨t,_⟩|⟨t,_⟩ <;> omega
    obtain ⟨i,j,wi,wj,ij⟩ := multi
    have := cap i wi
    have := cap j wj
    have h : 3 ≤ b := by omega
    have pair : Pair K b := by
      intro k
      refine ⟨fun w => (cap k w).2,?_⟩
      rintro (u|u)
      · rwa [show k = i by omega]
      · rwa [show k = j by omega]
    exact ⟨(pairIff finite hm rules h pair).mp rep,.inl ⟨b,h,pair⟩⟩
  · rintro ⟨rfl,⟨b,h,pair⟩|even⟩
    · exact (pairIff finite hm rules h pair).mpr rfl
    · obtain ⟨gap,t⟩ := evenPlain rules even
      exact (inverseTwoIff finite gap).mpr t

/-- The valuation statement of Proposition 7.3(ii) in stone coordinates. -/
theorem evenStones (finite : Bounded g) (rules : Plain g K 1) (ev : EvenFamily K)
    (n : ℕ) (hn : 1 ≤ n) : ∃ u, n = 2^(g.mover (n-1))*(2*u+1) := by
  obtain ⟨gap,t⟩ := evenPlain rules ev
  simpa [Nat.sub_add_cancel hn] using moverValuation finite gap t (n-1)

end Audit.Digit
