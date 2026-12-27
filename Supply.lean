import Coverage

/-! Sufficiency of the coverage test. The split realizing a lower
    color may have a very large parent. Only one child needs shifting. -/
namespace Audit.Digit
variable {g : Game} {b q j h z r x : ℕ}

/-- At positive height, the two endpoint intervals cover every target word.
    The first arity may be any k between 2 and b. -/
theorem endpoints {k : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k) (kb : k ≤ b)
    (hh : 1 ≤ h) (d : D b (h+1) z) :
    (∃ y, SumOf (D b h) k y ∧ z = y+1) ∨
    (∃ y, SumOf (D b h) b y ∧ z = y+(b-1)) := by
  have lo := (extremes hb (h+1)).2.2 _ d
  rw [repStep hb] at lo
  have hi := d.1
  obtain ⟨v,e,_⟩ := central hb h
  by_cases a : b*rep b h+(b-1) ≤ z
  · exact .inr ⟨z-(b-1),(sumsetDigits hb hb _ _).mpr (by omega),by omega⟩
  have l := Nat.mul_le_mul_right (rep b h) kb
  have u := Nat.mul_le_mul_right (b^h-1) hk
  have s := repGe hb h
  have m := Nat.mul_le_mul_left (b-2) (show 1 ≤ rep b h by omega)
  rw [Nat.mul_one] at m
  have id := repId hb h
  have aux : (b-1)*rep b h = (b-2)*rep b h+rep b h := by
    rw [← Nat.succ_mul,show (b-2).succ = b-1 by omega]
  exact .inl ⟨z-1,(sumsetDigits hb hk _ _).mpr (by omega),by omega⟩

/-- Choose a covered position together with a sum of actual words.
    In base two only the final coverage requirement is needed above height zero. -/
theorem supplyWord (hb : 2 ≤ b) (cover : Coverage g b q)
    (cap : b = 2 ∨ MaxArity g b) (l : g.s ≤ r) (u : r < q)
    (d : D b (h+1) z) :
    ∃ k c y p, g.rule k c ∧ J g.s q k c (p*q+r) ∧
      SumOf (D b h) k y ∧ z = y+p := by
  have lo := (extremes hb (h+1)).2.2 _ d
  rw [repStep hb] at lo
  by_cases hh : h = 0
  · subst h
    have hi := d.1
    rw [Nat.zero_add,Nat.pow_one] at hi
    obtain ⟨k,c,w,t⟩ := cover.1 z r (by omega) hi l u
    exact ⟨k,c,0,z,w,t,(sumsetDigits hb (g.valid _ _ w).1 0 0).mpr (by simp [rep]),by omega⟩
  obtain ⟨c,w,t⟩ := cover.2 r l u
  have first : ∃ k a, g.rule k a ∧ k ≤ b ∧ J g.s q k a (1*q+r) := by
    rcases cap with e | m
    · exact ⟨b,c,w,by omega,by rwa [show 1 = b-1 by omega]⟩
    · obtain ⟨k,a,s,v⟩ := cover.1 1 r (by omega) hb l u
      exact ⟨k,a,s,m.2 _ _ s,v⟩
  obtain ⟨k,a,s,kb,v⟩ := first
  rcases endpoints hb (g.valid _ _ s).1 kb (by omega) d with ⟨y,sy,e⟩|⟨y,sy,e⟩
  · exact ⟨k,a,y,1,s,v,sy,e⟩
  · exact ⟨b,c,y,b-1,w,t,sy,e⟩

/-- Lift the word construction to the original index, then to an actual split. -/
theorem forceLower (hb : 2 ≤ b) (cover : Coverage g b q)
    (cap : b = 2 ∨ MaxArity g b) (l : g.s ≤ r) (u : r < q)
    (higher : h < run b j) : g.Force (color b g.s q) (j*q+r) (h+1) := by
  have d := (runGe (h:=h+1) hb).mp higher
  obtain ⟨k,c,y,p,w,t,sy,idx⟩ := supplyWord hb cover cap l u d
  have hk := (g.valid _ _ w).1
  have a : SumOf (fun i => run b i = h) k y := monoSum sy fun _ _ => wordRun hb
  have shift := shiftSum (u:=b^(h+1)*(j/b^(h+1))) (by omega) a (by
    intro i hi
    rwa [runEq hb,Nat.add_mul_mod_self_left,← runEq hb])
  obtain ⟨n,e,parts⟩ := realize u t shift
  have de := Nat.mod_add_div j (b^(h+1))
  rw [show y+b^(h+1)*(j/b^(h+1))+p = j by omega] at e
  exact ⟨k,c,n,w,e,partsExist.mpr ⟨_,parts⟩⟩

/-- The zero, safety and coverage tests together verify both clauses of mex. -/
theorem digitSufficient (hb : 2 ≤ b) (gap : Gap g q) (test : ZeroTest g q)
    (safe : SafeRules g b q) (cover : Coverage g b q) (cap : b = 2 ∨ MaxArity g b) :
    g.mover = color b g.s q := by
  have zero := (zeroIff gap b).mpr test
  have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) gap.1
  apply Game.moverUnique.mp
  constructor
  · intro x
    by_cases a : g.s ≤ x%q
    · exact noPositiveSplit hb hq safe a
    rw [colorZero.mpr (by omega : x%q < g.s),zero]
    exact a
  · intro x v lt
    have l : g.s ≤ x%q := by
      by_contra hn
      have := (colorZero (b:=b)).mpr (by omega : x%q < g.s)
      omega
    have col : color b g.s q x = run b (x/q)+1 := colorPos.mpr ⟨l,rfl⟩
    cases v with
    | zero => exact (zero x).mpr l
    | succ h =>
      have d := forceLower hb cover cap l (Nat.mod_lt x hq)
        (by omega : h < run b (x/q))
      rwa [Nat.mul_comm,Nat.div_add_mod] at d

/-- Theorem 4.2(a) for a specified base. Necessity derives its maximality. -/
theorem inverseLarge (finite : Bounded g) (gap : Gap g q) (hq : 2 < q) (hb : 2 ≤ b) :
    g.mover = color b g.s q ↔
      MaxArity g b ∧ ZeroTest g q ∧ ArityTest g b q ∧ Coverage g b q := by
  constructor
  · intro eq
    have f := Game.moverUnique.mpr eq
    have test := (zeroIff gap b).mp (zeroLaw f)
    have ar := arityNecessary hb hq test (rulesNecessary hb f)
    obtain ⟨cover,cap⟩ := coverNecessary hb gap.1 finite f ar
    exact ⟨cap,test,ar,cover⟩
  · rintro ⟨cap,test,ar,cover⟩
    exact digitSufficient hb gap test (aritySafe hb ar) cover (.inr cap)

/-- Existence of a representation with some admissible parameters. -/
def Representable (g : Game) :=
  ∃ b s q, 2 ≤ b ∧ 1 ≤ s ∧ s < q ∧ g.mover = color b s q

/-- The least gap is unique. -/
theorem gapUnique {a : ℕ} (ga : Gap g a) (gq : Gap g q) : a = q := by
  rcases Nat.lt_trichotomy a q with h|h|h
  · exact False.elim (ga.2.2 (gq.2.1 _ (Nat.le_of_lt ga.1) h))
  · exact h
  · exact False.elim (gq.2.2 (ga.2.1 _ (Nat.le_of_lt gq.1) h))

/-- Only the base remains to be found after computing the first gap. -/
theorem atGap (gap : Gap g q) :
    Representable g ↔ ∃ b, 2 ≤ b ∧ g.mover = color b g.s q := by
  constructor
  · rintro ⟨b,s,a,hb,sl,su,e⟩
    obtain ⟨d,w⟩ := forcedGap sl su (Game.moverUnique.mpr e)
    exact ⟨b,hb,by rwa [← gapUnique w gap,← d]⟩
  · rintro ⟨b,hb,e⟩
    exact ⟨b,g.s,q,hb,g.basic.1,gap.1,e⟩

/-- Theorem 4.2(a) with the existential quantifiers of the paper. -/
theorem inverseLargeIff (finite : Bounded g) (gap : Gap g q)
    (hq : 2 < q) (mx : MaxArity g b) :
    Representable g ↔ ZeroTest g q ∧ ArityTest g b q ∧ Coverage g b q := by
  obtain ⟨c,w⟩ := mx.1
  have hb := (g.valid _ _ w).1
  rw [atGap gap]
  constructor
  · rintro ⟨a,ha,e⟩
    obtain ⟨m,d⟩ := (inverseLarge finite gap hq ha).mp e
    obtain ⟨k,r⟩ := m.1
    have := mx.2 _ _ r
    have := m.2 _ _ w
    rwa [show b = a by omega]
  · intro d
    exact ⟨b,hb,(inverseLarge finite gap hq hb).mpr ⟨mx,d⟩⟩

end Audit.Digit
