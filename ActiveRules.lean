import ZeroBlocks
import SafeCarries

/-! Necessity of safety and the active-rule lemma. -/
namespace Audit.Digit
variable {g : Game} {b q k c p x : ℕ}

/-- All carries of every rule avoid collisions at every height. -/
def SafeRules (g : Game) (b q : ℕ) :=
  ∀ k c p, g.rule k c → Carry g.s q k c p → Safe b k p

/-- Condition (1) of Theorem 4.2(a). The arity restriction also applies
    to rules with an empty carry interval. -/
def ArityTest (g : Game) (b q : ℕ) :=
  ∀ k c, g.rule k c →
    (k = b ∧ ∀ p, Carry g.s q k c p → 1 ≤ p ∧ p < b) ∨
    (k = b-1 ∧ ∀ p, Carry g.s q k c p → Thin b p)

/-- A collision would contradict the missing-value clause of mex. -/
theorem rulesNecessary (hb : 2 ≤ b) (f : g.IsF (color b g.s q)) :
    SafeRules g b q := by
  intro k c p rule hp h clash
  obtain ⟨x,n,j,e,hx,_,parts⟩ := (splitIffClash hb hp).mpr clash
  apply f.missing x
  rw [hx]
  exact ⟨k,c,n,rule,e,partsExist.mpr ⟨j,parts⟩⟩

/-- Conversely, safety rules out a split into the parent's positive color. -/
theorem noPositiveSplit (hb : 2 ≤ b) (hq : 0 < q) (safe : SafeRules g b q)
    (hx : g.s ≤ x%q) : ¬g.Force (color b g.s q) x (color b g.s q x) := by
  have val : color b g.s q x = run b (x/q)+1 := colorPos.mpr ⟨hx,rfl⟩
  rw [val]
  rintro ⟨k,c,n,r,e,w⟩
  have dec : x/q*q+x%q = c+n := by rw [Nat.mul_comm,Nat.div_add_mod,e]
  obtain ⟨i,p,si,idx,cover⟩ := extractCarry (Nat.mod_lt x hq) w dec
  obtain ⟨y,sy,m⟩ := reduceRun hb si
  apply safe k c p r ⟨_,hx,Nat.mod_lt x hq,cover⟩ (run b (x/q))
  refine ⟨y,sy,?_⟩
  rw [Nat.add_mod_eq_add_mod_right p m,← idx]
  exact (runEq hb).mp rfl

/-- The floor of the left endpoint gives a carry if the interval
    extends by at least s more positions. -/
theorem firstCarry {s : ℕ} (sq : s < q) (len : k*s+s ≤ k*(q-1)) :
    Carry s q k c ((k*s+c)/q) := by
  let x := k*s+c
  have eq := Nat.div_add_mod x q
  rw [Nat.mul_comm] at eq
  have u := Nat.mod_lt x (by omega : 0 < q)
  have e : x = k*s+c := rfl
  refine ⟨max s (x%q),by omega,by omega,?_⟩
  change J s q k c (x/q*q+_)
  unfold J
  omega

/-- Lemma 5.3(i). No rule is inactive for q > 2 under the zero test. -/
theorem active (hq : 2 < q) (test : ZeroTest g q) (r : g.rule k c) :
    ∃ p, Carry g.s q k c p := by
  obtain ⟨l,u⟩ := test k c r
  have := g.basic
  have hk := (g.valid _ _ r).1
  have m := Nat.mul_le_mul_right (g.s-1) hk
  have a : g.s ≤ q-1-g.s := by omega
  have v := Nat.mul_le_mul_right (q-1-g.s) hk
  have e : k*(q-1) = k*(q-1-g.s)+k*g.s := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (by omega : g.s ≤ q-1)]
  exact ⟨_,firstCarry (by omega) (by omega)⟩

/-- At least three parts force two consecutive carries. The only short
    exceptional interval starts inside a positive block for q = 3. -/
theorem consecutive (hq : 2 < q) (test : ZeroTest g q) (r : g.rule k c)
    (hk : 3 ≤ k) : ∃ p, Carry g.s q k c p ∧ Carry g.s q k c (p+1) := by
  obtain ⟨l,u⟩ := test k c r
  have := g.basic
  have m := Nat.mul_le_mul_right (g.s-1) hk
  have sq : g.s < q := by omega
  let x := k*g.s+c
  have e : x = k*g.s+c := rfl
  have eq := Nat.div_add_mod x q
  rw [Nat.mul_comm] at eq
  have d := Nat.mod_lt x (by omega : 0 < q)
  have extra : k*g.s+q+g.s ≤ k*(q-1)+x%q := by
    by_cases small : g.s = 1 ∧ q = 3 ∧ k = 3
    · obtain ⟨s,t,v⟩ := small
      subst q k
      rw [s] at e l ⊢
      omega
    have a : k*(q-1) = k*(q-1-g.s)+k*g.s := by
      rw [← Nat.mul_add,Nat.sub_add_cancel (by omega : g.s ≤ q-1)]
    have b := Nat.mul_le_mul_right (q-1-g.s) hk
    by_cases z : g.s = 1 ∧ q = 3
    · have y := Nat.mul_le_mul_right (q-1-g.s) (show 4 ≤ k by omega)
      omega
    omega
  refine ⟨x/q,firstCarry sq (by omega),g.s,by omega,sq,?_⟩
  unfold J
  rw [Nat.succ_mul]
  omega

/-- Every safe carry in base two is odd, irrespective of the arity. -/
theorem binaryOdd (hk : 2 ≤ k) (s : Safe 2 k p) : p%2 = 1 := by
  have e : p%2 ≠ 0 := fun w => s 0 ((clashZero (by decide) hk).mpr w)
  omega

/-- Lemma 5.3(ii). Each rule has arity two and its carry set is {1}. -/
theorem binaryActive (hq : 2 < q) (test : ZeroTest g q)
    (safe : SafeRules g 2 q) (r : g.rule k c) :
    k = 2 ∧ ∀ p, Carry g.s q k c p ↔ p = 1 := by
  have hk := (g.valid _ _ r).1
  have e : k = 2 := by
    by_contra hn
    obtain ⟨p,hp,hp'⟩ := consecutive hq test r (by omega)
    have := binaryOdd hk (safe _ _ _ r hp)
    have := binaryOdd hk (safe _ _ _ r hp')
    omega
  subst k
  have all (p : ℕ) (h : Carry g.s q 2 c p) : p = 1 :=
    (safeEven (by decide : 2 ≤ 2) (by decide)).mp (safe _ _ _ r h)
  obtain ⟨p,hp⟩ := active hq test r
  refine ⟨rfl,fun i => ⟨all i,fun hi => ?_⟩⟩
  rwa [hi,← all p hp]

/-- Safety forces the arity test when every rule is active. -/
theorem arityNecessary (hb : 2 ≤ b) (hq : 2 < q) (test : ZeroTest g q)
    (safe : SafeRules g b q) : ArityTest g b q := by
  intro k c r
  have hk := (g.valid _ _ r).1
  by_cases e : b = 2
  · subst b
    obtain ⟨a,d⟩ := binaryActive hq test safe r
    exact .inl ⟨a,fun p hp => by rw [(d p).mp hp]; decide⟩
  have l : 3 ≤ b := by omega
  obtain ⟨p,hp⟩ := active hq test r
  rcases safeArity l hk (safe _ _ _ r hp) with a|a
  · subst k; exact .inr ⟨rfl,fun j h => (safeThin l).mp (safe _ _ _ r h)⟩
  · subst k; exact .inl ⟨rfl,fun j h => (safeFull l).mp (safe _ _ _ r h)⟩

/-- The arity and carry tests suffice to exclude every positive collision. -/
theorem aritySafe (hb : 2 ≤ b) (ar : ArityTest g b q) : SafeRules g b q := by
  intro k c p r hp
  have hk := (g.valid _ _ r).1
  rcases ar k c r with ⟨a,t⟩|⟨a,t⟩
  · subst k
    have := t p hp
    by_cases e : b = 2
    · subst b; exact (safeEven (by decide) (by decide)).mpr (by omega)
    exact (safeFull (by omega)).mpr this
  · subst k; exact (safeThin (by omega)).mpr (t p hp)

end Audit.Digit
