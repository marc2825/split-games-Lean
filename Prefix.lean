import InverseBinary

/-! The parameter q in Section 6 is one plus the maximum terminal
    total. It need not coincide with the first gap. -/
namespace Audit.Digit
variable {g : Game} {b q k c x j r n : ℕ}

/-- The maximum-endpoint definition of q. -/
def MaxPeriod (g : Game) (q : ℕ) :=
  (∀ k c, g.rule k c → c+k*(g.s-1) < q) ∧
  ∃ k c, g.rule k c ∧ c+k*(g.s-1)+1 = q

/-- The four tests of Theorem 6.1. -/
def Four (g : Game) (b q : ℕ) :=
  (∀ x, Terminal g x ↔ g.s ≤ x ∧ x < q) ∧
  (∀ k c, g.rule k c → k = b-1 ∨ k = b) ∧
  (∀ k c, g.rule k c → q ≤ k*g.s+c) ∧
  ∃ c, g.rule b c ∧ b-1 ≤ c

/-- Agreement on an initial segment of n heaps. -/
def Agrees (g : Game) (b q n : ℕ) :=
  ∀ x, x < n → g.mover x = color b g.s q x

/-- On the prefix, the candidate inherits both mex clauses. -/
theorem localLaw (a : Agrees g b q n) (hx : x < n) :
    ¬g.Force (color b g.s q) x (color b g.s q x) ∧
    ∀ v, v < color b g.s q x → g.Force (color b g.s q) x v := by
  have eq : ∀ i, i < x → g.mover i = color b g.s q i := fun i h => a i (by omega)
  rw [← a x hx]
  exact ⟨fun w => g.moverLaw.missing x (g.forceCongr (fun i h => (eq i h).symm) w),
    fun v h => g.forceCongr eq (g.moverLaw.lower x v h)⟩

/-- The first b blocks have positive colors one and two only. -/
theorem prefixColor {s : ℕ} (hb : 2 ≤ b) (hq : 0 < q)
    (lt : x < b*q) (pos : s ≤ x%q) :
    color b s q x = if x < q then 1 else 2 := by
  have u := (Nat.div_lt_iff_lt_mul hq).mpr lt
  split
  next hx =>
    apply colorPos.mpr
    refine ⟨pos,?_⟩
    rw [Nat.div_eq_of_lt hx]
    exact wordRun hb ((heightZero _).mpr rfl)
  next hx =>
    have d : 1 ≤ x/q := Nat.div_pos (by omega) hq
    refine colorPos.mpr ⟨pos,wordRun hb ⟨by simpa using u,?_⟩⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    simpa [Nat.mod_eq_of_lt u] using d

/-- The first positive block has color one for every base. -/
theorem firstColor {s : ℕ} (hb : 2 ≤ b) (l : s ≤ x) (u : x < q) :
    color b s q x = 1 := by
  refine colorPos.mpr ⟨by rwa [Nat.mod_eq_of_lt u],?_⟩
  rw [Nat.div_eq_of_lt u]
  exact wordRun hb ((heightZero _).mpr rfl)

/-- Every positive position in blocks 1 through b−1 has color two. -/
theorem nextColor {s : ℕ} (hb : 2 ≤ b) (jl : 1 ≤ j) (ju : j < b)
    (l : s ≤ r) (u : r < q) : color b s q (j*q+r) = 2 ∧ j*q+r < b*q := by
  obtain ⟨_,d⟩ := block u j
  have hi := Nat.mul_le_mul_right q (show j+1 ≤ b from ju)
  rw [Nat.succ_mul] at hi
  have lo : q ≤ j*q := by simpa using Nat.mul_le_mul_right q jl
  have lt : j*q+r < b*q := by omega
  rw [prefixColor hb (by omega) lt (by rwa [d] : s ≤ (j*q+r)%q),if_neg (by omega)]
  exact ⟨rfl,lt⟩

/-- Color one in the prefix can only come from B₀. -/
theorem oneBelow {s : ℕ} (hb : 2 ≤ b) (hq : 0 < q)
    (lt : x < b*q) (one : color b s q x = 1) : x < q := by
  have pos := (colorPos.mp one).1
  rw [prefixColor hb hq lt pos] at one
  split at one <;> omega

/-- The first positive block forces the terminal coverage and minimum total tests. -/
theorem initialTests (hb : 2 ≤ b) (mq : MaxPeriod g q) (a : Agrees g b q (b*q)) :
    (∀ x, Terminal g x ↔ g.s ≤ x ∧ x < q) ∧
    (∀ k c, g.rule k c → q ≤ k*g.s+c) := by
  have hi : q ≤ b*q := by simpa using Nat.mul_le_mul_right q (show 1 ≤ b by omega)
  constructor
  · intro y
    constructor
    · rintro ⟨k,c,w,l,u⟩
      have := mq.1 _ _ w
      have := g.valid _ _ w
      omega
    · rintro ⟨l,u⟩
      have f := (localLaw a (by omega : y < b*q)).2 0 (by rw [firstColor hb l u]; decide)
      exact (firstPeriod (Nat.le_of_lt u)).mp f
  · intro k c w
    have := g.valid k c w
    by_contra hn
    have e := (localLaw a (by omega : k*g.s+c < b*q)).1
    rw [firstColor hb (by omega) (by omega)] at e
    exact e ⟨k,c,k*g.s,w,by omega,interval (l:=g.s) (u:=g.s)
      (fun i l u => firstColor hb l (by omega)) _ _ (by omega) (by omega)⟩

/-- The final heap of the prefix requires an arity-b rule of cost at least b−1. -/
theorem finalCost (hb : 2 ≤ b) (mb : MaxArity g b) (mq : MaxPeriod g q)
    (a : Agrees g b q (b*q)) : ∃ c, g.rule b c ∧ b-1 ≤ c := by
  have l := mq.1 _ _ g.least
  have hq : 0 < q := by omega
  have e : (b-1)*q+q = b*q := by rw [← Nat.succ_mul,show (b-1).succ = b by omega]
  obtain ⟨v,t⟩ := nextColor hb (by omega : 1 ≤ b-1) (by omega)
    (by omega : g.s ≤ q-1) (by omega : q-1 < q)
  obtain ⟨k,c,n,w,eq,si⟩ := (localLaw a t).2 1 (by rw [v]; decide)
  have u := sumBounds (l:=0) (u:=q-1) si (by
    intro i hi d
    have := oneBelow hb hq (by omega : i < b*q) d
    omega)
  have km := mb.2 _ _ w
  have cm := mq.1 _ _ w
  have m : k = b := by
    by_contra hn
    have := Nat.mul_le_mul_right (q-1) (show k ≤ b-1 by omega)
    have p : (b-1)*(q-1)+(b-1) = (b-1)*q := by
      rw [← Nat.mul_succ,show (q-1).succ = q by omega]
    omega
  subst k
  have z : b*(q-1)+b = b*q := by rw [← Nat.mul_succ,show (q-1).succ = q by omega]
  exact ⟨c,w,by omega⟩

/-- The final cost test implies q ≥ bs. -/
theorem periodBound (mq : MaxPeriod g q) (w : ∃ c, g.rule b c ∧ b-1 ≤ c) :
    b*g.s ≤ q := by
  obtain ⟨c,r,l⟩ := w
  have := mq.1 _ _ r
  have := g.basic
  have e : b*(g.s-1)+b = b*g.s := by rw [← Nat.mul_succ,show (g.s-1).succ = g.s by omega]
  omega

/-- An arity at most b−2 would force color two within the prefix. -/
theorem prefixArity (hb : 2 ≤ b) (mq : MaxPeriod g q)
    (a : Agrees g b q (b*q)) (bound : b*g.s ≤ q) (w : g.rule k c) :
    b-2 < k := by
  have s := g.basic
  have qb : b ≤ q := by
    have d := Nat.mul_le_mul_left b s.1
    rw [Nat.mul_one] at d; omega
  have valid := g.valid _ _ w
  have cost := mq.1 _ _ w
  have e : k*(g.s-1)+k = k*g.s := by
    rw [← Nat.mul_succ,show (g.s-1).succ = g.s by omega]
  have len := Nat.mul_le_mul_right (q-1) valid.1
  have sq : g.s < q := by omega
  by_contra hn
  let r := max g.s (k*g.s+c-q)
  have l : g.s ≤ r := le_max_left _ _
  have u : r < q := by unfold r; omega
  have cover : J g.s q k c (1*q+r) := by unfold J r; rw [Nat.one_mul]; omega
  have word : run b 1 = 1 := by
    apply wordRun hb
    refine ⟨by simpa,fun i hi => ?_⟩
    rw [show i = 0 by omega]
    simp [Nat.mod_eq_of_lt (show 1 < b by omega)]
  have si := interval (P:=fun i => run b i = 1) (l:=1) (u:=1)
    (fun i li ui => by rwa [show i = 1 by omega]) k k (by simp) (by simp)
  obtain ⟨n,eq,parts⟩ := realize u cover si
  obtain ⟨v,t⟩ := nextColor hb (by omega : 1 ≤ k+1) (by omega) l u
  have no := (localLaw a t).1
  rw [v] at no
  exact no ⟨k,c,n,w,eq,partsExist.mpr ⟨_,parts⟩⟩

/-- The prefix forces all four arithmetic conditions. -/
theorem fourNecessary (hb : 2 ≤ b) (mb : MaxArity g b) (mq : MaxPeriod g q)
    (a : Agrees g b q (b*q)) : Four g b q := by
  obtain ⟨z,t⟩ := initialTests hb mq a
  have last := finalCost hb mb mq a
  refine ⟨z,?_,t,last⟩
  intro k c w
  have := prefixArity hb mq a (periodBound mq last) w
  have := mb.2 _ _ w
  omega

/-- Under the four tests every carry is in [1,b−1]. -/
theorem shortCarries (mb : MaxArity g b) (mq : MaxPeriod g q)
    (tests : Four g b q) (w : g.rule k c) {p : ℕ} (hp : Carry g.s q k c p) :
    1 ≤ p ∧ p < b := by
  obtain ⟨r,l,u,d,t⟩ := hp
  have cost := mq.1 _ _ w
  have min := tests.2.2.1 _ _ w
  have low : 1 ≤ p := by
    by_contra hn
    rw [show p = 0 by omega,Nat.zero_mul] at d
    omega
  refine ⟨low,?_⟩
  have sc := g.basic
  have z := tests.2.2.1 _ _ g.least
  have y := Nat.mul_le_mul_right g.s (mb.2 _ _ g.least)
  have km := mb.2 _ _ w
  have e : k*(q-1)+k = k*q := by rw [← Nat.mul_succ,show (q-1).succ = q by omega]
  have a : k*(g.s-1)+k = k*g.s := by
    rw [← Nat.mul_succ,show (g.s-1).succ = g.s by omega]
  by_contra hn
  have pq := Nat.mul_le_mul_right q (show b ≤ p by omega)
  by_cases h : k = b
  · subst k; omega
  have small := Nat.mul_le_mul_right q (show k+1 ≤ b by omega)
  rw [Nat.succ_mul] at small
  omega

/-- The minimum-cost rule covers B₁. The high-cost arity-b rule
    covers the remaining blocks. -/
theorem fourCover (hb : 2 ≤ b) (mb : MaxArity g b) (mq : MaxPeriod g q)
    (tests : Four g b q) : Coverage g b q := by
  have bound := periodBound mq tests.2.2.2
  have s := g.basic
  have qb : b ≤ q := by
    have d := Nat.mul_le_mul_left b s.1
    rw [Nat.mul_one] at d; omega
  have small : ∀ r, g.s ≤ r → r < q → J g.s q g.d g.s (1*q+r) := by
    intro r l u
    have a := Nat.mul_le_mul_right g.s (mb.2 _ _ g.least)
    have d := Nat.mul_le_mul_right (q-1) s.2.2.1
    unfold J
    rw [Nat.one_mul]
    omega
  obtain ⟨c,w,lo⟩ := tests.2.2.2
  have rest : ∀ j r, 2 ≤ j → j < b → g.s ≤ r → r < q → J g.s q b c (j*q+r) := by
    intro j r jl ju l u
    have h := mq.1 _ _ w
    have d : b*(g.s-1)+b = b*g.s := by
      rw [← Nat.mul_succ,show (g.s-1).succ = g.s by omega]
    have e : b*(q-1)+b = b*q := by rw [← Nat.mul_succ,show (q-1).succ = q by omega]
    have x := Nat.mul_le_mul_right q jl
    have y := Nat.mul_le_mul_right q (show j+1 ≤ b from ju)
    rw [Nat.succ_mul] at y
    unfold J; omega
  constructor
  · intro j r jl ju l u
    by_cases e : j = 1
    · subst j; exact ⟨_,_,g.least,small r l u⟩
    exact ⟨_,_,w,rest j r (by omega) ju l u⟩
  · intro r l u
    by_cases e : b = 2
    · have d := mb.2 _ _ g.least
      exact ⟨g.s,by rw [show b = g.d by omega]; exact g.least,
        by rw [show b-1 = 1 by omega,show b = g.d by omega]; exact small r l u⟩
    exact ⟨c,w,rest _ _ (by omega) (by omega) l u⟩

/-- The four tests imply all mex constraints via the inverse theorem's
    sufficiency construction. This works without splitting off q = 2. -/
theorem fourSufficient (hb : 2 ≤ b) (mb : MaxArity g b) (mq : MaxPeriod g q)
    (tests : Four g b q) : g.mover = color b g.s q := by
  have sq := mq.1 _ _ g.least
  have gap : Gap g q := ⟨by omega,fun x l u => (tests.1 x).mpr ⟨l,u⟩,
    fun h => Nat.lt_irrefl _ ((tests.1 q).mp h).2⟩
  have z : ZeroTest g q := by
    intro k c w
    have l := mq.1 _ _ w
    rw [Nat.mod_eq_of_lt (by omega : c < q)]
    exact ⟨(g.valid _ _ w).2.2.1,l⟩
  have ar : ArityTest g b q := by
    intro k c w
    rcases tests.2.1 k c w with e|e
    · refine .inr ⟨e,fun p hp => ?_⟩
      obtain ⟨l,u⟩ := shortCarries mb mq tests w hp
      exact ⟨0,p,by simp,l,u,by intro i; simp⟩
    · exact .inl ⟨e,fun _ => shortCarries mb mq tests w⟩
  exact digitSufficient hb gap z (aritySafe hb ar) (fourCover hb mb mq tests) (.inr mb)

/-- Theorem 6.1. Global agreement, the bq-term test, and all four
    arithmetic tests are equivalent for the maximum-endpoint period. -/
theorem sharpPrefix (mb : MaxArity g b) (mq : MaxPeriod g q) :
    (g.mover = color b g.s q ↔ Agrees g b q (b*q)) ∧
    (Agrees g b q (b*q) ↔ Four g b q) := by
  obtain ⟨c,r⟩ := mb.1
  have hb := (g.valid _ _ r).1
  have restrict : g.mover = color b g.s q → Agrees g b q (b*q) :=
    fun e i _ => congrFun e i
  exact ⟨⟨restrict,fun a => fourSufficient hb mb mq (fourNecessary hb mb mq a)⟩,
    ⟨fourNecessary hb mb mq,fun t => restrict (fourSufficient hb mb mq t)⟩⟩

end Audit.Digit
