import Prefix

/-! Exact failure at the last term in the sharp prefix theorem. -/
namespace Audit.Digit
variable {g : Game} {b q x y : ℕ}

/-- The color-one interval and a lower bound for color two on the prefix. -/
theorem prefixParts (hb : 2 ≤ b) (hq : 0 < q) (lt : y < b*q) (s : ℕ) :
    (color b s q y = 1 → s ≤ y ∧ y < q) ∧
    (color b s q y = 2 → q+s ≤ y) := by
  constructor
  · intro one
    exact ⟨Nat.le_trans (colorPos.mp one).1 (Nat.mod_le _ _),oneBelow hb hq lt one⟩
  · intro two
    have pos := (colorPos.mp two).1
    rw [prefixColor hb hq lt pos] at two
    have lo : q ≤ y := by split at two <;> omega
    have d : 1 ≤ y/q := Nat.div_pos lo hq
    have := Nat.div_add_mod y q
    have m := Nat.mul_le_mul_left q d
    rw [Nat.mul_one] at m
    omega

/-- The hypotheses describe the three relevant intervals before the last term. -/
theorem almostPrefix (hb : 2 ≤ b) (gap : Gap g q) (test : ZeroTest g q)
    (min1 : ∀ k c, g.rule k c → q ≤ k*g.s+c)
    (min2 : ∀ k c, g.rule k c → b*q ≤ k*(q+g.s)+c)
    (cover : ∀ x, q+g.s ≤ x → x < b*q-1 → ∃ k c, g.rule k c ∧ J g.s q k c x) :
    Agrees g b q (b*q-1) := by
  have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) gap.1
  have zero := (zeroIff gap b).mpr test
  apply Game.prefixMex
  · intro x hx
    by_cases l : x%q < g.s
    · rw [colorZero.mpr l,zero]; omega
    have col := prefixColor hb hq (by omega : x < b*q) (by omega : g.s ≤ x%q)
    rw [col]
    split
    next u =>
      rintro ⟨k,c,n,r,e,w⟩
      have := min1 k c r
      have := sumBounds (l:=g.s) (u:=q) w (by
        intro y hi a
        have := (prefixParts hb hq (by omega : y < b*q) g.s).1 a
        omega)
      omega
    next =>
      rintro ⟨k,c,n,r,e,w⟩
      have := min2 k c r
      have := sumBounds (l:=q+g.s) (u:=n) w (by
        intro y hi a
        exact ⟨(prefixParts hb hq (by omega : y < b*q) g.s).2 a,hi⟩)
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
    have h : color b g.s q x = 2 := col
    obtain ⟨k,c,w,lo,hi⟩ := cover x ((prefixParts hb hq (by omega) _).2 h) hx
    rw [show v = 1 by omega]
    exact ⟨k,c,x-c,w,by omega,interval (l:=g.s) (u:=q-1)
      (fun _ a d => firstColor hb a (by omega)) _ _ (by omega) (by omega)⟩

/-- If every color-one total is below the final position, its actual value
    is one while the proposed color is two. -/
theorem lastMismatch (hb : 2 ≤ b) (gap : Gap g q) (test : ZeroTest g q)
    (a : Agrees g b q (b*q-1)) (top : ∀ k c, g.rule k c → k*(q-1)+c < b*q-1) :
    g.mover (b*q-1) = 1 ∧ color b g.s q (b*q-1) = 2 := by
  have sq := gap.1
  have hq : 0 < q := by omega
  have id : (b-1)*q+q = b*q := by rw [← Nat.succ_mul,show (b-1).succ = b by omega]
  have de : b*q-1 = (b-1)*q+(q-1) := by omega
  have col : color b g.s q (b*q-1) = 2 := by
    rw [de]
    exact (nextColor hb (by omega) (by omega) (by omega) (by omega)).1
  have l : g.s ≤ (b*q-1)%q := (colorPos.mp col).1
  have force := ((zeroIff gap b).mpr test _).mpr l
  have ne := (forceZero g.moverLaw _).mp (g.forceCongr (fun i hi => (a i hi).symm) force)
  refine ⟨?_,col⟩
  by_contra hn
  obtain ⟨k,c,n,w,eq,si⟩ := g.forceCongr (fun i hi => a i hi)
    (g.moverLaw.lower (b*q-1) 1 (by omega))
  have := sumBounds (l:=0) (u:=q-1) si (by
    intro i hi d
    have := oneBelow hb hq (by omega : i < b*q) d
    omega)
  have := top k c w
  omega

/-- The explicit two-rule game of Proposition 6.2. The auxiliary opponent
    parameters are chosen minimally and do not enter the mover value. -/
def sharpGame (b : ℕ) (hb : 3 ≤ b) : Game where
  rule k c := (k = b-1 ∨ k = b) ∧ c = b-2
  s := b-2
  A := b-2
  d := b-1
  D := (b-1)*(b-2)+(b-2)
  valid := by
    intro k c w
    obtain ⟨u,e⟩ := w
    have := Nat.mul_le_mul_right (b-2) (show b-1 ≤ k by omega)
    omega
  least := ⟨.inl rfl,rfl⟩
  first := by intro k w; have := w.1; omega
  play := Nat.le_refl _
  attains := ⟨b-1,b-2,⟨.inl rfl,rfl⟩,rfl⟩

/-- Arithmetic of the two-rule example, for every b ≥ 3 including b = 3. -/
theorem sharpFamily (hb : 3 ≤ b) (s : g.s = b-2)
    (rules : ∀ k c, g.rule k c ↔ (k = b-1 ∨ k = b) ∧ c = g.s)
    (e : q = b*g.s-1) :
    MaxArity g b ∧ MaxPeriod g q ∧ Agrees g b q (b*q-1) ∧
    g.mover (b*q-1) = 1 ∧ color b g.s q (b*q-1) = 2 := by
  have big : g.rule b g.s := (rules _ _).mpr ⟨.inr rfl,rfl⟩
  have small : g.rule (b-1) g.s := (rules _ _).mpr ⟨.inl rfl,rfl⟩
  have mul (k x : ℕ) (h : 0 < x) : k*(x-1)+k = k*x := by
    rw [← Nat.mul_succ,show (x-1).succ = x by omega]
  have pred (x : ℕ) : (b-1)*x+x = b*x := by
    rw [← Nat.succ_mul,show (b-1).succ = b by omega]
  have bs : b ≤ b*g.s := by simpa using Nat.mul_le_mul_left b (show 1 ≤ g.s by omega)
  have sq : g.s < q := by omega
  have endB := mul b g.s (by omega)
  have maxT : MaxPeriod g q := by
    refine ⟨?_,b,g.s,big,by omega⟩
    intro k c w
    obtain ⟨a,d⟩ := (rules k c).mp w
    have := Nat.mul_le_mul_right (g.s-1) (show k ≤ b by omega)
    omega
  have mx : MaxArity g b := ⟨⟨_,big⟩,by
    intro k c w; have := ((rules k c).mp w).1; omega⟩
  have gap : Gap g q := by
    refine ⟨sq,fun x l u => ⟨_,_,big,l,by omega⟩,?_⟩
    rintro ⟨k,c,w,_,hi⟩
    have := maxT.1 k c w
    omega
  have z : ZeroTest g q := by
    intro k c w
    have l := maxT.1 k c w
    rw [Nat.mod_eq_of_lt (by omega : c < q)]
    exact ⟨(g.valid _ _ w).2.2.1,l⟩
  have h1 := pred g.s
  have h2 := pred q
  have h3 := mul b q (by omega)
  have h4 := mul (b-1) q (by omega)
  have hb' : 2 ≤ b := by omega
  have a : Agrees g b q (b*q-1) := by
    apply almostPrefix hb' gap z
    · intro k c w
      obtain ⟨ar,d⟩ := (rules k c).mp w
      have := Nat.mul_le_mul_right g.s (show b-1 ≤ k by omega)
      omega
    · intro k c w
      obtain ⟨ar,d⟩ := (rules k c).mp w
      have low := Nat.mul_le_mul_right (q+g.s) (show b-1 ≤ k by omega)
      rw [Nat.mul_add] at low
      omega
    · intro x lo hi
      by_cases d : x ≤ (b-1)*(q-1)+g.s
      · exact ⟨_,_,small,by unfold J; omega⟩
      have t := Nat.mul_le_mul_right (q-1) (show 2 ≤ b-1 by omega)
      exact ⟨_,_,big,by unfold J; omega⟩
  refine ⟨mx,maxT,a,lastMismatch hb' gap z a ?_⟩
  intro k c w
  have := Nat.mul_le_mul_right (q-1) (mx.2 k c w)
  have := ((rules k c).mp w).2
  omega

/-- Proposition 6.2. For every b ≥ 3 the last check is indispensable. -/
theorem prefixSharp (b : ℕ) (hb : 3 ≤ b) :
    let g := sharpGame b hb
    let q := b*(b-2)-1
    MaxArity g b ∧ MaxPeriod g q ∧ Agrees g b q (b*q-1) ∧
      g.mover (b*q-1) = 1 ∧ color b (b-2) q (b*q-1) = 2 :=
  sharpFamily (g:=sharpGame b hb) hb rfl (fun _ _ => Iff.rfl) rfl

end Audit.Digit
