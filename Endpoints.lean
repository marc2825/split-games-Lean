import Prefix

/-! Reducing the arity-b coverage condition to two endpoint tests. -/
namespace Audit.Digit
variable {g : Game} {b q k c : ℕ}

/-- The two endpoint comparisons, written using witnesses for the extrema. -/
def Ends (g : Game) (b q : ℕ) :=
  (∃ k c, g.rule k c ∧ k*g.s+c ≤ q+g.s) ∧ ∃ c, g.rule b c ∧ b-1 ≤ c

/-- If the positive blocks are covered, the extreme positions give witnesses. -/
theorem endsNecessary (hb : 2 ≤ b) (sq : g.s < q) (cover : Coverage g b q) :
    Ends g b q := by
  obtain ⟨k,c,r,l,_⟩ := cover.1 1 g.s le_rfl hb le_rfl sq
  obtain ⟨a,w,_,u⟩ := cover.2 (q-1) (by omega) (by omega)
  have x : (b-1)*q+q = b*q := by rw [← Nat.succ_mul,show (b-1).succ = b by omega]
  have y : b*(q-1)+b = b*q := by rw [← Nat.mul_succ,show (q-1).succ = q by omega]
  rw [Nat.one_mul] at l
  exact ⟨⟨k,c,r,l⟩,a,w,by omega⟩

/-- Every arity-b cost is strictly below s+b. Otherwise the interval
    reaches B_b and also meets an earlier block, forcing a forbidden carry. -/
theorem fullCost (hq : 2 < q) (test : ZeroTest g q)
    (ar : ArityTest g b q) (r : g.rule b c) : c < g.s+b := by
  have hb := (g.valid _ _ r).1
  obtain ⟨lo,hi⟩ := test _ _ r
  obtain ⟨p,car⟩ := active hq test r
  rcases ar _ _ r with ⟨_,safe⟩|⟨bad,_⟩
  · have u := (safe p car).2
    obtain ⟨j,_,ju,l,_⟩ := car
    have lim := Nat.mul_le_mul_right q (show p+1 ≤ b from u)
    rw [Nat.succ_mul] at lim
    have e : b*(q-1)+b = b*q := by rw [← Nat.mul_succ,show (q-1).succ = q by omega]
    by_contra hn
    exact Nat.lt_irrefl b (safe b ⟨g.s,le_rfl,by omega,by unfold J; omega⟩).2
  · omega

/-- A uniform inequality controls both adjacency and the last block. -/
theorem endsBound (hb : 3 ≤ b) (hq : 2 < q) (test : ZeroTest g q)
    (ar : ArityTest g b q) (ends : Ends g b q) :
    b*g.s + 2*b ≤ (b-1)*q+3 := by
  obtain ⟨⟨k,c,r,l⟩,a,w,_⟩ := ends
  obtain ⟨v,u⟩ := test _ _ w
  have s := g.basic
  have ck := g.valid _ _ r
  have kb : b-1 ≤ k := by rcases ar _ _ r with ⟨e,_⟩|⟨e,_⟩ <;> omega
  by_cases one : g.s = 1
  · rw [one,Nat.mul_one] at l ⊢
    by_cases t : b = 3
    · subst b; omega
    have := Nat.mul_le_mul_left (b-1) (show 3 ≤ q by omega)
    omega
  · have e : b*(g.s-1)+b = b*g.s := by
      rw [← Nat.mul_succ,show (g.s-1).succ = g.s by omega]
    have d := Nat.mul_le_mul_left b (show 2 ≤ g.s by omega)
    have m := Nat.mul_le_mul_left (b-3) (show 2 ≤ q by omega)
    have z : (b-1)*q = (b-3)*q+2*q := by
      rw [← Nat.add_mul,show b-3+2 = b-1 by omega]
    omega

/-- Endpoint witnesses suffice for arity at least three. -/
theorem endsLarge (hb : 3 ≤ b) (hq : 2 < q) (test : ZeroTest g q)
    (ar : ArityTest g b q) (ends : Ends g b q) : Coverage g b q := by
  have bd := endsBound hb hq test ar ends
  obtain ⟨⟨k,c,r,l⟩,a,w,hi⟩ := ends
  have upper := fullCost hq test ar w
  have cost := g.valid _ _ r
  have kb : b-1 ≤ k := by rcases ar _ _ r with ⟨e,_⟩|⟨e,_⟩ <;> omega
  have grow := Nat.mul_le_mul_right (q-1) kb
  have id (t : ℕ) : t*(q-1)+t = t*q := by
    rw [← Nat.mul_succ,show (q-1).succ = q by omega]
  have top := id b
  have bot := id (b-1)
  have endH : (b-1)*q+q = b*q := by rw [← Nat.succ_mul,show (b-1).succ = b by omega]
  constructor
  · intro j v jl ju vl vu
    have t := Nat.mul_le_mul_right q (show j+1 ≤ b from ju)
    rw [Nat.succ_mul] at t
    have m : q ≤ j*q := by simpa using Nat.mul_le_mul_right q jl
    by_cases z : j*q+v ≤ k*(q-1)+c
    · exact ⟨k,c,r,by unfold J; omega⟩
    · exact ⟨b,a,w,by unfold J; omega⟩
  · intro v vl vu
    exact ⟨a,w,by unfold J; omega⟩

/-- Proposition 8.1. Under the structural tests the two witnesses are
    equivalent to coverage. Only the inequality s < q from Gap is needed. -/
theorem endpointTest (hq : 2 < q) (mb : MaxArity g b)
    (test : ZeroTest g q) (ar : ArityTest g b q) :
    Coverage g b q ↔ Ends g b q := by
  obtain ⟨a,w⟩ := mb.1
  have hb := (g.valid _ _ w).1
  have := test _ _ w
  refine ⟨endsNecessary hb (by omega),fun ends => ?_⟩
  by_cases t : b = 2
  · subst b
    obtain ⟨⟨k,c,r,l⟩,_⟩ := ends
    have d := mb.2 _ _ r
    have v := g.valid _ _ r
    have e : k = 2 := by omega
    subst k
    constructor
    · intro j i jl ju il iu
      rw [show j = 1 by omega]
      exact ⟨2,c,r,by unfold J; omega⟩
    · intro i il iu
      exact ⟨c,r,by unfold J; omega⟩
  exact endsLarge (by omega) hq test ar ends

end Audit.Digit
