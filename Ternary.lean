import FixedArity

/-! The redundant binary rules in Corollary 7.1 and their exact count. -/
namespace Audit.Digit
variable {g : Game} {C : ℕ → Prop} {u c : ℕ}

/-- A ternary rule together with an arbitrary collection of binary costs. -/
def Added (g : Game) (C : ℕ → Prop) :=
  ∀ k c, g.rule k c ↔ (k = 3 ∧ c = 2) ∨ (k = 2 ∧ C c)

def AllowedCost (c : ℕ) := ∃ u, Bits 3 u ∧ (c = 6*u+2 ∨ c = 6*u+3)

/-- The reference game has just the rule (3,2). -/
def original : Game where
  rule k c := k = 3 ∧ c = 2
  s := 2
  d := 3
  A := 2
  D := 8
  valid := by intro k c r; obtain ⟨rfl,rfl⟩ := r; decide
  least := ⟨rfl,rfl⟩
  first := by intro k r; exact Nat.le_of_eq r.1.symm
  play := by decide
  attains := ⟨3,2,⟨rfl,rfl⟩,rfl⟩

/-- The old mex value is exactly the candidate with parameters (3,2,6). -/
theorem originalEq : original.mover = color 3 2 6 :=
  (singlePhysical (g:=original) (m:=1) (b:=3) (by decide) (fun _ _ => Iff.rfl)).2

/-- Removing the least significant ternary digit shifts all other tests. -/
theorem ternaryBits (u : ℕ) : Bits 3 u ↔ u%3 ≤ 1 ∧ Bits 3 (u/3) := by
  have e (i : ℕ) : u / 3^(i+1) = u/3 / 3^i := by
    rw [Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
  constructor
  · intro d
    exact ⟨by simpa using d 0,fun i => by rw [← e]; exact d (i+1)⟩
  · rintro ⟨v,d⟩ i
    cases i with
    | zero => simpa using v
    | succ i => rw [e]; exact d i

/-- The safe-carry word condition is the ternary digit test on u. -/
theorem ternaryThin (u : ℕ) : Thin 3 (u+1) ↔ Bits 3 u := by
  rw [ternaryBits]
  constructor
  · rintro ⟨n,r,e,l,v,bits⟩
    exact ⟨by omega,by rwa [show u/3 = n by omega]⟩
  · rintro ⟨v,d⟩
    exact ⟨u/3,u%3+1,by omega,by omega,by omega,d⟩

/-- The added interval covers the entire indicated positive block. -/
theorem binaryBlock (e : c = 6*u+2 ∨ c = 6*u+3) {r : ℕ} (l : 2 ≤ r) (v : r < 6) :
    J 2 6 2 c ((u+1)*6+r) := by unfold J; omega

/-- No other positive block can intersect this interval. -/
theorem binaryCarry (e : c = 6*u+2 ∨ c = 6*u+3) (p : ℕ) :
    Carry 2 6 2 c p ↔ p = u+1 := by
  constructor
  · rintro ⟨r,l,v,w⟩
    unfold J at w; omega
  · rintro rfl
    exact ⟨2,by decide,by decide,binaryBlock e (by decide) (by decide)⟩

/-- Each cost with the correct low residue leaves the first gap unchanged. -/
theorem addedGap (rules : Added g C)
    (res : ∀ c, C c → c%6 = 2 ∨ c%6 = 3) :
    g.s = 2 ∧ Gap g 6 ∧ ZeroTest g 6 := by
  have base := (rules 3 2).mpr (.inl ⟨rfl,rfl⟩)
  have s : g.s = 2 := by
    have := g.valid _ _ base
    rcases (rules _ _).mp g.least with h|h
    · exact h.2
    · have := res _ h.2; omega
  refine ⟨s,⟨by omega,?_,?_⟩,?_⟩
  · intro x l u
    exact ⟨3,2,base,by omega,by rw [s]; omega⟩
  · rintro ⟨k,c,w,l,u⟩
    rw [s] at u
    rcases (rules _ _).mp w with h|h
    · omega
    · have := res _ h.2; omega
  · intro k c w
    rw [s]
    rcases (rules _ _).mp w with h|h
    · omega
    · have := res _ h.2; omega

/-- Corollary 7.1, equivalence of all values, including simultaneous additions. -/
theorem ternaryIff (rules : Added g C) :
    g.mover = original.mover ↔ ∀ c, C c → AllowedCost c := by
  rw [originalEq]
  constructor
  · intro eq c w
    have f := Game.moverUnique.mpr eq
    obtain ⟨s,gap⟩ := forcedGap (by decide) (by decide) f
    rw [s] at f
    have bin := (rules 2 c).mpr (.inr ⟨rfl,w⟩)
    have z := (zeroIff gap 3).mp (zeroLaw f) _ _ bin
    have e : c = 6*(c/6)+2 ∨ c = 6*(c/6)+3 := by rw [← s] at z; omega
    have safe := rulesNecessary (by decide) f 2 c (c/6+1) bin
      (by rw [← s]; exact (binaryCarry e _).mpr rfl)
    exact ⟨c/6,(ternaryThin _).mp ((safeThin (by decide : 3 ≤ 3)).mp safe),e⟩
  · intro all
    obtain ⟨s,gap,z⟩ := addedGap rules (by
      intro c w; obtain ⟨u,_,e⟩ := all _ w; omega)
    have old := (rules 3 2).mpr (.inl ⟨rfl,rfl⟩)
    have mx : MaxArity g 3 := ⟨⟨_,old⟩,by intro k c r; have := (rules _ _).mp r; omega⟩
    have ar : ArityTest g 3 6 := by
      intro k c r
      rw [s]
      rcases (rules k c).mp r with ⟨rfl,rfl⟩|⟨rfl,w⟩
      · refine .inl ⟨rfl,?_⟩
        rintro p ⟨i,l,v,t⟩
        unfold J at t; omega
      · obtain ⟨u,d,e⟩ := all c w
        refine .inr ⟨rfl,fun p hp => ?_⟩
        rw [(binaryCarry e p).mp hp]
        exact (ternaryThin u).mpr d
    have cov : Coverage g 3 6 := by
      constructor
      · intro j i l u v t
        exact ⟨3,2,old,by unfold J; rw [s]; omega⟩
      · intro i v t
        exact ⟨2,old,by unfold J; rw [s]; omega⟩
    have := digitSufficient (by decide : 2 ≤ 3) gap z
      (aritySafe (by decide) ar) cov (.inr mx)
    rwa [s] at this

/-- A bijective enumeration by integers 0 through n−1. -/
def Counts (P : ℕ → Prop) (n : ℕ) := ∃ f : ℕ → ℕ,
  (∀ i j, i < n → j < n → f i = f j → i = j) ∧
  (∀ x, P x ↔ ∃ i, i < n ∧ x = f i)

/-- Appending either of two consecutive residues doubles the exact count. -/
theorem doubleCount {P Q : ℕ → Prop} {n m r : ℕ} (hm : 2 ≤ m)
    (eq : ∀ x, Q x ↔ ∃ u, P u ∧ (x = m*u+r ∨ x = m*u+r+1))
    (size : Counts P n) : Counts Q (n*2) := by
  obtain ⟨f,inj,onto⟩ := size
  refine ⟨fun i => m*f (i/2)+r+i%2,?_,?_⟩
  · intro i j l u e
    dsimp only at e
    have v : f (i/2) = f (j/2) := by
      rcases Nat.lt_trichotomy (f (i/2)) (f (j/2)) with d|d|d
      · have t := Nat.mul_le_mul_left m (show f (i/2)+1 ≤ f (j/2) from d)
        rw [Nat.mul_add,Nat.mul_one] at t; omega
      · exact d
      · have t := Nat.mul_le_mul_left m (show f (j/2)+1 ≤ f (i/2) from d)
        rw [Nat.mul_add,Nat.mul_one] at t; omega
    have := inj _ _ (by omega) (by omega) v
    rw [v] at e; omega
  · intro x
    rw [eq]
    constructor
    · rintro ⟨y,p,d⟩
      obtain ⟨i,l,rfl⟩ := (onto _).mp p
      rcases d with d|d
      · exact ⟨2*i,by omega,by dsimp only; rw [show 2*i/2 = i by omega]; omega⟩
      · exact ⟨2*i+1,by omega,by dsimp only; rw [show (2*i+1)/2 = i by omega]; omega⟩
    · rintro ⟨i,l,rfl⟩
      exact ⟨_,(onto _).mpr ⟨i/2,by omega,rfl⟩,by dsimp only; omega⟩

/-- There are exactly 2^h binary words interpreted in base three below 3^h. -/
theorem countBits (h : ℕ) : Counts (fun u => u < 3^h ∧ Bits 3 u) (2^h) := by
  induction h with
  | zero =>
    simp only [Nat.pow_zero]
    refine ⟨fun _ => 0,by intros; omega,?_⟩
    intro x
    constructor
    · rintro ⟨l,_⟩; exact ⟨0,by omega,by dsimp only; omega⟩
    · rintro ⟨i,_,rfl⟩; exact ⟨by simp,by intro j; simp⟩
  | succ h ih =>
    rw [Nat.pow_succ,Nat.pow_succ]
    refine doubleCount (m:=3) (r:=0) (by decide) ?_ ih
    intro x
    rw [ternaryBits x]
    constructor
    · rintro ⟨l,v,d⟩
      exact ⟨x/3,⟨by omega,d⟩,by omega⟩
    · rintro ⟨i,⟨l,v⟩,e⟩
      exact ⟨by omega,by omega,by rwa [show x/3 = i by omega]⟩

/-- Corollary 7.1, exact number of allowed costs in [1,6·3^h]. -/
theorem countCosts (h : ℕ) :
    Counts (fun c => 1 ≤ c ∧ c ≤ 6*3^h ∧ AllowedCost c) (2^(h+1)) := by
  rw [Nat.pow_succ]
  refine doubleCount (m:=6) (r:=2) (by decide) ?_ (countBits h)
  intro x
  constructor
  · rintro ⟨lo,hi,u,d,e⟩
    exact ⟨u,⟨by omega,d⟩,by omega⟩
  · rintro ⟨u,⟨l,d⟩,e⟩
    exact ⟨by omega,by omega,u,d,by omega⟩

end Audit.Digit
