import Carry

/-! The first gap and zero-block test, Lemma 4.1. -/
namespace Audit.Digit
variable {g : Game} {b s q x k n : ℕ}

/-- Totals obtained by using only terminal parts, before periodic extension. -/
def Terminal (g : Game) (x : ℕ) :=
  ∃ k c, g.rule k c ∧ c ≤ x ∧ x ≤ c + k*(g.s-1)

/-- The first gap in the union of the terminal intervals, starting at s. -/
def Gap (g : Game) (q : ℕ) :=
  g.s < q ∧ (∀ x, g.s ≤ x → x < q → Terminal g x) ∧ ¬Terminal g q

/-- Each terminal interval stays within a single positive block. -/
def ZeroTest (g : Game) (q : ℕ) :=
  ∀ k c, g.rule k c → g.s ≤ c%q ∧ c%q + k*(g.s-1) < q

/-- The zero set of the proposed function is independent of its base. -/
theorem colorZero : color b s q x = 0 ↔ x%q < s := by
  unfold color; split <;> omega

/-- Zero is forceable exactly at heaps of nonzero value. -/
theorem forceZero {F : ℕ → ℕ} (f : g.IsF F) (x : ℕ) :
    g.Force F x 0 ↔ F x ≠ 0 := by
  constructor
  · intro w e; exact f.missing x (by rwa [e])
  · intro e; exact f.lower x 0 (by omega)

/-- At a solution, the proposed zero blocks are exactly the heaps avoiding a zero split. -/
theorem zeroLaw (f : g.IsF (color b s q)) (x : ℕ) :
    g.Force (color b s q) x 0 ↔ s ≤ x%q := by
  rw [forceZero f,ne_eq,colorZero,Nat.not_lt]

/-- A total from a terminal interval always has a split of zero-colored parts. -/
theorem terminalSplit (b q : ℕ) (ht : Terminal g x) :
    ∃ k c n, g.rule k c ∧ x = c+n ∧ SumOf (fun y => color b g.s q y = 0) k n := by
  obtain ⟨k,c,r,l,u⟩ := ht
  have := g.basic
  refine ⟨k,c,x-c,r,by omega,interval (l:=0) (u:=g.s-1) ?_ k _ (by simp) (by omega)⟩
  intro y _ d
  exact colorZero.mpr (Nat.lt_of_le_of_lt (Nat.mod_le y q) (by omega))

/-- Up to and including the first possible wrap, every zero child is terminal. -/
theorem firstPeriod (hx : x ≤ q) :
    g.Force (color b g.s q) x 0 ↔ Terminal g x := by
  refine ⟨?_, terminalSplit b q⟩
  rintro ⟨k,c,n,r,e,w⟩
  have := g.valid k c r
  have u := sumBounds (l:=0) (u:=g.s-1) w (by
    intro y hy d
    have z := colorZero.mp d
    rw [Nat.mod_eq_of_lt (by omega : y < q)] at z
    omega)
  exact ⟨k,c,r,by omega,by omega⟩

/-- Lemma 4.1, first assertion. Both parameters are forced by the mex law. -/
theorem forcedGap (sl : 1 ≤ s) (sq : s < q) (f : g.IsF (color b s q)) :
    s = g.s ∧ Gap g q := by
  obtain ⟨below,atLeast⟩ := Game.firstActive f
  have eq : s = g.s := by
    have a := Nat.mod_le g.s q
    rw [ne_eq,colorZero] at atLeast
    have t : ¬ s < g.s := by
      intro e
      have := colorZero.mp (below _ e)
      rw [Nat.mod_eq_of_lt sq] at this
      omega
    omega
  subst s
  refine ⟨rfl,sq,fun y yl yu => ?_,?_⟩
  · rw [← firstPeriod (b:=b) (Nat.le_of_lt yu),zeroLaw f,Nat.mod_eq_of_lt yu]
    exact yl
  · rw [← firstPeriod (b:=b) (Nat.le_refl q),zeroLaw f,Nat.mod_self]
    omega

/-- A zero-colored sum has remainder at most k times the last zero position. -/
theorem sumRemainder (w : SumOf (fun y => color b s q y = 0) k n) :
    n%q ≤ k*(s-1) := by
  induction k generalizing n with
  | zero => simp [SumOf] at w; simp [w]
  | succ k ih =>
    obtain ⟨a,z,rfl,ha,hz⟩ := w
    have := colorZero.mp ha
    rw [Nat.add_mod,Nat.succ_mul]
    exact Nat.le_trans (Nat.mod_le _ _) (by have := ih hz; omega)

/-- Lemma 4.1, necessity of the residue inequalities, even without a gap assumption. -/
theorem zeroNecessary (hq : 0 < q)
    (law : ∀ x, g.Force (color b g.s q) x 0 → g.s ≤ x%q) :
    ZeroTest g q := by
  intro k c r
  have a := law c (terminalSplit b q ⟨k,c,r,by omega,by omega⟩)
  refine ⟨a,?_⟩
  by_contra hn
  have z := law (c+(q-c%q)) (terminalSplit b q ⟨k,c,r,by omega,by omega⟩)
  have below := Nat.mod_lt c hq
  rw [← Nat.mod_add_mod, Nat.add_sub_of_le (by omega : c%q ≤ q),Nat.mod_self] at z
  have := g.basic
  omega

/-- Lemma 4.1, the union of the zero splits equals the positive blocks
    exactly when every rule passes the residue inequalities. -/
theorem zeroIff (gap : Gap g q) (b : ℕ) :
    (∀ x, g.Force (color b g.s q) x 0 ↔ g.s ≤ x%q) ↔ ZeroTest g q := by
  have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) gap.1
  constructor
  · exact fun law => zeroNecessary hq (fun x => (law x).mp)
  · intro test x
    constructor
    · rintro ⟨k,c,n,r,rfl,w⟩
      obtain ⟨l,u⟩ := test k c r
      have m := sumRemainder w
      rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega : c%q+n%q < q)]
      omega
    · intro l
      obtain ⟨k,c,n,r,e,w⟩ := terminalSplit b q (gap.2.1 _ l (Nat.mod_lt x hq))
      have := g.valid _ _ r
      refine ⟨k,c,n+q*(x/q),r,?_,shiftSum (by omega) w ?_⟩
      · have := Nat.mod_add_div x q; omega
      · intro y hy
        rwa [colorZero,Nat.add_mul_mod_self_left,← colorZero]

end Audit.Digit
