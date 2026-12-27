import Sharpness

/-! The shorter prefix test for physical games (Proposition 8.2). -/
namespace Audit.Digit
variable {g : Game} {b q k c n : ℕ}

def Physical (g : Game) := ∀ k c, g.rule k c → k-1 ≤ c

/-- Last tested index, inclusive. -/
def cutoff (b s q : ℕ) := if b ≤ 3 then q-1 else (b-1)*q+s

/-- Agreement just through the first block supplies tests one and three. -/
theorem firstTests (hb : 2 ≤ b) (mq : MaxPeriod g q) (a : Agrees g b q q) :
    (∀ x, Terminal g x ↔ g.s ≤ x ∧ x < q) ∧
    (∀ k c, g.rule k c → q ≤ k*g.s+c) := by
  constructor
  · intro y
    constructor
    · rintro ⟨k,c,w,l,u⟩
      have := mq.1 _ _ w
      have := g.valid _ _ w
      omega
    · rintro ⟨l,u⟩
      have f := (localLaw a u).2 0 (by rw [firstColor hb l u]; decide)
      exact (firstPeriod (Nat.le_of_lt u)).mp f
  · intro k c w
    have := g.valid k c w
    by_contra hn
    have e := (localLaw a (by omega : k*g.s+c < q)).1
    rw [firstColor hb (by omega) (by omega)] at e
    exact e ⟨k,c,k*g.s,w,by omega,interval (l:=g.s) (u:=g.s)
      (fun i l u => firstColor hb l (by omega)) _ _ (by omega) (by omega)⟩

/-- A low arity with k−1 ≤ s produces a collision at the first
    positive position of block k+1, strictly within the shortened test. -/
theorem shortConflict (mq : MaxPeriod g q) (a : Agrees g b q (cutoff b g.s q+1))
    (w : g.rule k c) (ks : k-1 ≤ g.s) : b-2 < k := by
  have v := g.valid _ _ w
  have s := g.basic
  have u := mq.1 _ _ w
  by_contra hn
  have hb : 2 ≤ b := by omega
  have sq : g.s < q := by omega
  have id : k*(g.s-1)+k = k*g.s := by
    rw [← Nat.mul_succ,show (g.s-1).succ = g.s by omega]
  have len := Nat.mul_le_mul_right (q-1) v.1
  have d : J g.s q k c (1*q+g.s) := by unfold J; rw [Nat.one_mul]; omega
  have word : run b 1 = 1 := by
    apply wordRun hb
    refine ⟨by simpa,fun i hi => ?_⟩
    rw [show i = 0 by omega]
    simp [Nat.mod_eq_of_lt (show 1 < b by omega)]
  have si := interval (P:=fun i => run b i = 1) (l:=1) (u:=1)
    (fun i li ui => by rwa [show i = 1 by omega]) k k (by simp) (by simp)
  obtain ⟨n,eq,parts⟩ := realize sq d si
  have t := Nat.mul_le_mul_right q (show k+1 ≤ b-1 by omega)
  have le : (k+1)*q+g.s < cutoff b g.s q+1 := by
    rw [cutoff,if_neg (by omega : ¬b ≤ 3)]; omega
  have no := (localLaw a le).1
  rw [(nextColor hb (by omega) (by omega) le_rfl sq).1] at no
  exact no ⟨k,c,n,w,eq,partsExist.mpr ⟨_,parts⟩⟩

/-- Proposition 8.2, sufficiency. The minimum-cost arity first bounds
    s from below. This avoids selecting a separate minimum-arity rule. -/
theorem shortTest (mb : MaxArity g b) (mq : MaxPeriod g q) (phys : Physical g)
    (a : Agrees g b q (cutoff b g.s q+1)) : g.mover = color b g.s q := by
  obtain ⟨c,r⟩ := mb.1
  have hb := (g.valid _ _ r).1
  have enough : q ≤ cutoff b g.s q+1 := by
    unfold cutoff
    have := Nat.mul_le_mul_right q (show 1 ≤ b-1 by omega)
    rw [Nat.one_mul] at this; split <;> omega
  obtain ⟨zero,min⟩ := firstTests hb mq (fun i hi => a i (by omega))
  have ds := phys _ _ g.least
  have d := shortConflict mq a g.least ds
  refine fourSufficient hb mb mq ⟨zero,?_,min,c,r,phys _ _ r⟩
  intro k v w
  have := mb.2 _ _ w
  by_cases h : k = b
  · exact .inr h
  have := shortConflict mq a w (by omega)
  omega

/-- Agreement up to but excluding the sharp endpoint. The bound B
    applies only to positive positions of the later blocks. -/
theorem beforeCut (hb : 2 ≤ b) (gap : Gap g q) (z : ZeroTest g q) (B : ℕ)
    (cap : n ≤ b*q)
    (low : ∀ k c, g.rule k c → n ≤ k*g.s+c ∨ q ≤ k*g.s+c)
    (high : ∀ k c, g.rule k c → B ≤ k*(q+g.s)+c)
    (pos : ∀ x, x < n → q ≤ x → g.s ≤ x%q → x < B)
    (all : ∀ x, q+g.s ≤ x → x < B → ∃ k c, g.rule k c ∧ J g.s q k c x) :
    Agrees g b q n := by
  have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) gap.1
  have zero := (zeroIff gap b).mpr z
  apply Game.prefixMex
  · intro x hx
    by_cases l : x%q < g.s
    · rw [colorZero.mpr l,zero]; omega
    rw [prefixColor hb hq (by omega : x < b*q) (by omega : g.s ≤ x%q)]
    split
    next u =>
      rintro ⟨k,c,m,r,e,w⟩
      have := low k c r
      have := sumBounds (l:=g.s) (u:=q) w (by
        intro y hi d
        have := (prefixParts hb hq (by omega : y < b*q) g.s).1 d
        omega)
      omega
    next u =>
      have := pos x hx (by omega) (by omega)
      rintro ⟨k,c,m,r,e,w⟩
      have := high k c r
      have := sumBounds (l:=q+g.s) (u:=m) w (by
        intro y hi d
        exact ⟨(prefixParts hb hq (by omega : y < b*q) g.s).2 d,hi⟩)
      omega
  · intro x hx v lt
    have l : g.s ≤ x%q := by
      by_contra hn
      rw [colorZero.mpr (by omega : x%q < g.s)] at lt; omega
    by_cases e : v = 0
    · subst v; exact (zero x).mpr l
    have col := prefixColor hb hq (by omega : x < b*q) l
    split at col
    · omega
    have lo := (prefixParts hb hq (by omega : x < b*q) g.s).2 col
    obtain ⟨k,c,w,left,right⟩ := all x lo (pos _ hx (by omega) l)
    rw [show v = 1 by omega]
    exact ⟨k,c,x-c,w,by omega,interval (l:=g.s) (u:=q-1)
      (fun _ i j => firstColor hb i (by omega)) _ _ (by omega) (by omega)⟩

end Audit.Digit
