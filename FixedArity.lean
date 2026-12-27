import Endpoints

/-! Proposition 7.3(i). The minimum discard may be positive. -/
namespace Audit.Digit
variable {g : Game} {b C m q : ℕ}

/-- A maximum cost attained at the common arity. -/
def Fixed (g : Game) (b C : ℕ) :=
  g.rule b C ∧ ∀ k c, g.rule k c → k = b ∧ c ≤ C

/-- With one arity, any digit representation bounds the cost spread. -/
theorem widthNecessary (fixed : Fixed g b C) (rep : Representable g) :
    C-g.s ≤ b-1 := by
  obtain ⟨r,all⟩ := fixed
  have hb := (g.valid _ _ r).1
  have finite : Bounded g := ⟨b+C,fun k c w => by have := all k c w; omega⟩
  obtain ⟨q,gap⟩ := gapExists finite
  have := g.basic
  have := gap.1
  by_cases e : q = 2
  · subst q
    obtain ⟨w,z⟩ := (inverseTwoIff finite gap).mp rep
    have a := (all _ _ w).1
    have := (z _ _ r).2 (by omega)
    omega
  have mx : MaxArity g b := ⟨⟨_,r⟩,fun k c w => Nat.le_of_eq (all k c w).1⟩
  obtain ⟨t,a,_⟩ := (inverseLargeIff finite gap (by omega) mx).mp rep
  have := fullCost (by omega) t a r
  omega

/-- A spread of at most b−1 joins the extreme terminal intervals and
    supplies the four tests at the maximum period. -/
theorem widthFormula (fixed : Fixed g b C) (physical : b-1 ≤ g.s)
    (width : C-g.s ≤ b-1) :
    g.mover = color b g.s (C+b*(g.s-1)+1) := by
  obtain ⟨r,all⟩ := fixed
  have v := g.valid _ _ r
  have hb := v.1
  have s := g.basic
  have d := (all _ _ g.least).1
  have least : g.rule b g.s := by rw [← d]; exact g.least
  have mx : MaxArity g b := ⟨⟨_,r⟩,fun k c w => Nat.le_of_eq (all k c w).1⟩
  have mq : MaxPeriod g (C+b*(g.s-1)+1) := by
    refine ⟨?_,b,C,r,rfl⟩
    intro k c w
    obtain ⟨rfl,_⟩ := all _ _ w
    omega
  have join : C ≤ g.s+b*(g.s-1)+1 := by
    by_cases e : g.s = 1
    · omega
    have := Nat.mul_le_mul_left b (show 1 ≤ g.s-1 by omega)
    rw [Nat.mul_one] at this; omega
  apply fourSufficient hb mx mq
  refine ⟨?_,fun k c w => .inr (all _ _ w).1,?_,C,r,by omega⟩
  · intro x
    constructor
    · rintro ⟨k,c,w,l,u⟩
      have := g.valid _ _ w
      have := mq.1 _ _ w
      omega
    · rintro ⟨l,u⟩
      by_cases t : x < C
      · exact ⟨_,_,least,l,by omega⟩
      exact ⟨_,_,r,by omega,by omega⟩
  · intro k c w
    have := g.valid _ _ w
    have e : b*(g.s-1)+b = b*g.s := by
      rw [← Nat.mul_succ,show (g.s-1).succ = g.s by omega]
    rw [(all _ _ w).1]
    omega

/-- Proposition 7.3(i). The physical lower bound on the least cost
    suffices, independently of the minimum stone size. -/
theorem fixedIff (fixed : Fixed g b C) (physical : b-1 ≤ g.s) :
    Representable g ↔ C-g.s ≤ b-1 := by
  refine ⟨widthNecessary fixed,fun h => ?_⟩
  have v := g.valid _ _ fixed.1
  exact ⟨b,g.s,C+b*(g.s-1)+1,v.1,g.basic.1,by omega,widthFormula fixed physical h⟩

/-- Special case of a single rule without discards. -/
theorem singlePhysical (hm : 1 ≤ m)
    (rule : ∀ k c, g.rule k c ↔ k = b ∧ c = (b-1)*m) :
    g.s = (b-1)*m ∧ g.mover = color b g.s (b*(g.s-1)+g.s+1) := by
  obtain ⟨d,e⟩ := (rule _ _).mp g.least
  have fixed : Fixed g b g.s := by
    refine ⟨by rw [← d]; exact g.least,?_⟩
    intro k c w
    have := (rule _ _).mp w
    omega
  have phys : b-1 ≤ g.s := by
    have f := Nat.mul_le_mul_left (b-1) hm
    rw [Nat.mul_one] at f; omega
  rw [Nat.add_comm (b*(g.s-1))]
  exact ⟨e,widthFormula fixed phys (by omega)⟩

end Audit.Digit
