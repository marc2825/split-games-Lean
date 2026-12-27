import ActiveRules

/-! Necessity of the two coverage tests in the inverse digit theorem. -/
namespace Audit.Digit
variable {g : Game} {b q h j r k c p : ℕ}

/-- A finite rule set, encoded by a common bound on the two coordinates. -/
def Bounded (g : Game) := ∃ m, ∀ k c, g.rule k c → k ≤ m ∧ c ≤ m

/-- Any rule set given by a finite list has the required uniform bound. -/
theorem boundedList (L : List (ℕ × ℕ)) (all : ∀ k c, g.rule k c → (k,c) ∈ L) :
    Bounded g := by
  have aux (l : List (ℕ × ℕ)) : ∃ m, ∀ k c, (k,c) ∈ l → k ≤ m ∧ c ≤ m := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons a l ih =>
      obtain ⟨m,hm⟩ := ih
      refine ⟨m+a.1+a.2,fun k c w => ?_⟩
      rcases List.mem_cons.mp w with e|e
      · subst a; simp only; omega
      · have := hm k c e; omega
  obtain ⟨m,hm⟩ := aux L
  exact ⟨m,fun k c w => hm k c (all k c w)⟩

/-- Both coverage requirements of Theorem 4.2(a). -/
def Coverage (g : Game) (b q : ℕ) :=
  (∀ j r, 1 ≤ j → j < b → g.s ≤ r → r < q →
    ∃ k c, g.rule k c ∧ J g.s q k c (j*q+r)) ∧
  (∀ r, g.s ≤ r → r < q →
    ∃ c, g.rule b c ∧ J g.s q b c ((b-1)*q+r))

/-- The maximum arity is attained and is a bound on all rules. -/
def MaxArity (g : Game) (b : ℕ) :=
  (∃ c, g.rule b c) ∧ ∀ k c, g.rule k c → k ≤ b

/-- A higher run supplies a monochromatic split with a lower run. -/
theorem lowerSplit (f : g.IsF (color b g.s q)) (l : g.s ≤ r) (u : r < q)
    (higher : h < run b j) :
    ∃ k c i p, g.rule k c ∧ SumOf (fun a => run b a = h) k i ∧
      j = i+p ∧ J g.s q k c (p*q+r) := by
  obtain ⟨a,d⟩ := block u j
  have col : color b g.s q (j*q+r) = run b j+1 :=
    colorPos.mpr (by rw [a,d]; exact ⟨l,rfl⟩)
  obtain ⟨k,c,n,w,e,z⟩ := f.lower (j*q+r) (h+1) (by omega)
  obtain ⟨i,p,si,eq,t⟩ := extractCarry u z e
  exact ⟨k,c,i,p,w,si,eq,t⟩

/-- The first b−1 nonzero indices must be covered at their original positions. -/
theorem earlyCover (hb : 2 ≤ b) (f : g.IsF (color b g.s q))
    (jl : 1 ≤ j) (ju : j < b) (l : g.s ≤ r) (u : r < q) :
    ∃ k c, g.rule k c ∧ J g.s q k c (j*q+r) := by
  have greater : 0 < run b j := by
    by_contra hn
    have d := (runEq hb).mp (show run b j = 0 by omega)
    rw [Nat.zero_add,Nat.pow_one,Nat.mod_eq_of_lt ju,heightZero] at d
    omega
  obtain ⟨k,c,i,p,w,si,e,t⟩ := lowerSplit f l u greater
  have z := sumBounds (l:=0) (u:=0) si (by
    intro y hy d
    have dy := (runEq hb).mp d
    rw [Nat.zero_add,Nat.pow_one,Nat.mod_eq_of_lt (by omega : y < b),heightZero] at dy
    omega)
  rw [Nat.mul_zero] at z
  exact ⟨k,c,w,by rwa [show j = p by omega]⟩

/-- A common bound on k and c bounds every carry, independent of height. -/
theorem carryBound (finite : Bounded g) (q : ℕ) :
    ∃ m, ∀ k c p, g.rule k c → Carry g.s q k c p → p ≤ m := by
  obtain ⟨m,hm⟩ := finite
  refine ⟨m*(q-1)+m,?_⟩
  rintro k c p w ⟨r,_,u,_,hi⟩
  obtain ⟨a,d⟩ := hm k c w
  have := Nat.mul_le_mul_right (q-1) a
  have l : p ≤ p*q := by simpa using Nat.mul_le_mul_left p (show 1 ≤ q by omega)
  omega

/-- The highest word forces arity b and carry b−1. Bounds are needed
    only on active rules, which also handles the q = 2 necessity proof. -/
theorem lastCover (hb : 2 ≤ b) (finite : Bounded g) (f : g.IsF (color b g.s q))
    (cap : ∀ k c p, g.rule k c → Carry g.s q k c p → k ≤ b ∧ (k = b → p < b))
    (l : g.s ≤ r) (u : r < q) :
    ∃ c, g.rule b c ∧ J g.s q b c ((b-1)*q+r) := by
  obtain ⟨m,hm⟩ := carryBound finite q
  let h := m+1
  have high : h < run b (b^(h+1)-1) :=
    Nat.lt_of_lt_of_eq (Nat.lt_succ_self h) (wordRun hb (extremes hb (h+1)).2.1).symm
  obtain ⟨k,c,i,p,w,si,e,t⟩ := lowerSplit f l u high
  have car : Carry g.s q k c p := ⟨r,l,u,t⟩
  have mp := hm k c p w car
  obtain ⟨kb,up⟩ := cap k c p w car
  have pos := repLt hb (h+1)
  have bd := sumBounds (l:=0) (u:=b^h-1) si (by
    intro y hy d
    have dy := (runEq hb).mp d
    rw [Nat.mod_eq_of_lt (by omega : y < b^(h+1))] at dy
    have := dy.1
    omega)
  have big : m+1 < b^h := Nat.lt_pow_self hb
  have id := (central hb h).1
  have ar : k = b := by
    by_contra hn
    have lt := Nat.mul_le_mul_right (b^h-1) (show k+1 ≤ b by omega)
    rw [Nat.succ_mul] at lt
    omega
  subst k
  have := up rfl
  exact ⟨c,w,by rwa [show b-1 = p by omega]⟩

/-- Arity and mex force coverage, and the proposed base is attained. -/
theorem coverNecessary (hb : 2 ≤ b) (sq : g.s < q) (finite : Bounded g)
    (f : g.IsF (color b g.s q)) (ar : ArityTest g b q) :
    Coverage g b q ∧ MaxArity g b := by
  have cap : ∀ k c p, g.rule k c → Carry g.s q k c p → k ≤ b ∧ (k = b → p < b) := by
    intro k c p w car
    rcases ar k c w with ⟨a,t⟩|⟨a,_⟩
    · exact ⟨by omega,fun _ => (t p car).2⟩
    · omega
  obtain ⟨c,w,_⟩ := lastCover hb finite f cap (Nat.le_refl _) sq
  refine ⟨⟨fun _ _ => earlyCover hb f,fun _ => lastCover hb finite f cap⟩,⟨c,w⟩,?_⟩
  intro k d rule
  rcases ar k d rule with ⟨a,_⟩|⟨a,_⟩ <;> omega

end Audit.Digit
