import CarryBounds

/-! The low-arity branch of Lemma 5.2(ii) and the binary exception. -/
namespace Audit.Digit
variable {b k p h n : ℕ}

/-- Every base-b digit of n is either zero or one. -/
def Bits (b n : ℕ) := ∀ i : ℕ, n / b^i % b ≤ 1

/-- The allowed carry at arity b−1. The units digit need not be binary. -/
def Thin (b p : ℕ) := ∃ n r, p = b*n+r ∧ 1 ≤ r ∧ r < b ∧ Bits b n

/-- A word uses only 0 and 1 precisely when each suffix is at most a repunit. -/
theorem bitsIff (hb : 2 ≤ b) : Bits b n ↔ ∀ h, n % b^h ≤ rep b h := by
  have step : ∀ i, n % b^(i+1) = n % b^i + b^i * (n / b^i % b) := by
    intro i
    rw [Nat.pow_succ,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_mod n (b^i) b,
      Nat.mod_add_div]
  constructor
  · intro e h
    induction h with
    | zero => simp [rep,Nat.mod_one]
    | succ i ih =>
      rw [step,rep]
      have := Nat.mul_le_mul_left (b^i) (e i)
      rw [Nat.mul_one] at this
      omega
  · intro e i
    have a := e (i+1)
    rw [step,rep] at a
    have := repLt hb i
    apply Nat.le_of_not_gt
    intro hn
    have m := Nat.mul_le_mul_left (b^i) (show 2 ≤ n/b^i%b from hn)
    rw [Nat.mul_two] at m
    have fr := Nat.le_add_left (b^i*(n/b^i%b)) (n%b^i)
    omega

/-- With arity b−1 the translated difference interval ends at a multiple. -/
theorem thinWindow (hb : 3 ≤ b) (t : ℕ) :
    Window b (b-1) p h t ↔
    p ≤ t*b^(h+1) ∧ t*b^(h+1)+b*(rep b h+1) ≤ p+b^(h+1) := by
  have := central (show 2 ≤ b by omega) h
  have := repId (show 2 ≤ b by omega) h
  unfold Window
  rw [Nat.mul_add b (rep b h),Nat.mul_one]
  omega

/-- Neither the zero residue nor the upper forbidden interval is allowed. -/
theorem thinResidue (hb : 3 ≤ b) :
    ¬Clash b (b-1) p h ↔ 0 < p%b^(h+1) ∧ p%b^(h+1) < b*(rep b h+1) := by
  have hb' : 2 ≤ b := by omega
  have m := Nat.mod_add_div p (b^(h+1))
  rw [Nat.mul_comm] at m
  have e := repLt hb' h
  have small := Nat.mul_le_mul_left b (show rep b h+1 ≤ b^h by omega)
  rw [Nat.mul_comm b (b^h),← Nat.pow_succ,Nat.succ_eq_add_one] at small
  have bot := Nat.div_mul_le_self p (b^(h+1))
  have top := Nat.mod_lt p (Nat.pow_pos (by omega : 0 < b) (n:=h+1))
  rw [clashWindow hb' (by omega)]
  constructor
  · intro s
    constructor
    · apply Nat.lt_of_not_ge
      intro hn
      exact s ⟨p/b^(h+1),(thinWindow hb _).mpr (by omega)⟩
    · apply Nat.lt_of_not_ge
      intro hn
      exact s ⟨p/b^(h+1)+1,(thinWindow hb _).mpr (by rw [Nat.succ_mul]; omega)⟩
  · rintro ⟨l,u⟩ ⟨t,w⟩
    have a := (thinWindow hb _).mp w
    by_cases d : t ≤ p/b^(h+1)
    · have := Nat.mul_le_mul_right (b^(h+1)) d
      omega
    · have v := Nat.mul_le_mul_right (b^(h+1)) (show p/b^(h+1)+1 ≤ t by omega)
      rw [Nat.succ_mul] at v
      omega

/-- The nonzero units digit and the binary quotient describe all safe carries. -/
theorem safeThin (hb : 3 ≤ b) : Safe b (b-1) p ↔ Thin b p := by
  have d : 2 ≤ b := by omega
  have u : 0 < b := by omega
  have bound (i : ℕ) : p%b^(i+1) < b*(rep b i+1) ↔ p/b%b^i ≤ rep b i := by
    rw [Nat.pow_succ,Nat.mul_comm (b^i),Nat.mul_comm b (rep b i+1),
      ← Nat.div_lt_iff_lt_mul u,Nat.mod_mul_right_div_self]
    omega
  constructor
  · intro s
    have l := ((thinResidue hb).mp (s 0)).1
    rw [Nat.zero_add,Nat.pow_one] at l
    exact ⟨p/b,p%b,(Nat.div_add_mod p b).symm,l,Nat.mod_lt p u,
      (bitsIff d).mpr fun i => (bound i).mp ((thinResidue hb).mp (s i)).2⟩
  · rintro ⟨n,r,e,l,v,bits⟩ i
    have low : p%b = r := by rw [e,Nat.mul_add_mod,Nat.mod_eq_of_lt v]
    have div : p/b = n := by rw [e,Nat.mul_add_div u,Nat.div_eq_of_lt v,Nat.add_zero]
    apply (thinResidue hb).mpr
    constructor
    · have z := Nat.mod_le (p%b^(i+1)) b
      rw [Nat.pow_succ,Nat.mod_mul_left_mod,low] at z
      rw [Nat.pow_succ]; omega
    · rw [bound,div]
      exact (bitsIff d).mp bits i

/-- Lemma 5.2(ii), including the converse for both arities. -/
theorem safeLargeBase (hb : 3 ≤ b) (hk : 2 ≤ k) :
    Safe b k p ↔ (k = b ∧ 1 ≤ p ∧ p < b) ∨ (k = b-1 ∧ Thin b p) := by
  constructor
  · intro s
    rcases safeArity hb hk s with rfl | rfl
    · exact .inr ⟨rfl,(safeThin hb).mp s⟩
    · exact .inl ⟨rfl,(safeFull hb).mp s⟩
  · rintro (⟨rfl,hp⟩|⟨rfl,hp⟩)
    · exact (safeFull hb).mpr hp
    · exact (safeThin hb).mpr hp

/-- In base two d = 2^h−1, so the sum condition is a single divisibility. -/
theorem binaryClash (hk : 2 ≤ k) :
    Clash 2 k p h ↔ (p+(k-1)*(2^h-1)) % (2^h*2) = 0 := by
  have e : rep 2 h = 2^h-1 := (baseTwo h _).mp (extremes (by decide) h).1
  have v : k*(2^h-1) = (k-1)*(2^h-1)+(2^h-1) := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ k)]
  rw [clashWindow (by decide) hk,← Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨t,w⟩
    unfold Window at w
    rw [e,v,Nat.pow_succ] at w
    exact ⟨t,by rw [Nat.mul_comm _ t]; omega⟩
  · rintro ⟨t,eq⟩
    rw [Nat.mul_comm _ t] at eq
    refine ⟨t,?_⟩
    unfold Window
    rw [e,v,Nat.pow_succ]
    omega

/-- Adding the same number to both residues preserves and reflects equality. -/
theorem cancelMod {x y m : ℕ} (hm : 0 < m) (a : ℕ) :
    (x+a)%m = (y+a)%m ↔ x%m = y%m := by
  refine ⟨fun e => ?_, Nat.add_mod_eq_add_mod_right a⟩
  have t := Nat.add_mod_eq_add_mod_right (a*m-a) e
  have l : a ≤ a*m := by simpa using Nat.mul_le_mul_left a hm
  rwa [Nat.add_assoc,Nat.add_assoc y,Nat.add_sub_of_le l,
    Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right] at t

/-- At even arity, collision at height h flips bit h of k−1 modulo 2^(h+1). -/
theorem evenClash (hk : 2 ≤ k) (he : k%2 = 0) :
    Clash 2 k p h ↔ (p+2^h)%(2^h*2) = (k-1)%(2^h*2) := by
  have pos : 0 < 2^h := Nat.pow_pos (by decide)
  let u := (k-1)/2
  have e : k-1 = 2*u+1 := by unfold u; omega
  have z : (k-1)*(2^h-1)+(k-1) = 2^h+u*(2^h*2) := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel pos,e]
    ring
  rw [binaryClash hk,← Nat.zero_mod (2^h*2),← cancelMod (by omega : 0 < 2^h*2) (k-1),
    Nat.add_assoc,z,← Nat.add_assoc,Nat.add_mul_mod_self_right,Nat.zero_add]

/-- Two extensions of the same low bits either agree or differ by a half period. -/
theorem extendBit {x y m : ℕ} (hm : 0 < m) (e : x%m = y%m) :
    x%(m*2) = y%(m*2) ∨ (x+m)%(m*2) = y%(m*2) := by
  have aux (a : ℕ) : a%(m*2) = a%m ∨ a%(m*2) = a%m+m := by
    have l := Nat.mod_add_div (a%(m*2)) m
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at l
    rcases Nat.mod_two_eq_zero_or_one (a/m) with h|h <;> simp [h] at l <;> omega
  have flip : (x+m)%(m*2) = (x%(m*2)+m)%(m*2) := (Nat.mod_add_mod ..).symm
  have low := Nat.mod_lt y hm
  rcases aux x with a | a <;> rcases aux y with d | d
  · left; omega
  · right; rw [flip,a,e,Nat.mod_eq_of_lt (by omega : y%m+m < m*2),d]
  · right
    rw [flip,a,e,Nat.add_assoc,← Nat.mul_two,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega),d]
  · left; omega

/-- Lemma 5.2(iii), even arity. Avoidance forces agreement in every bit. -/
theorem safeEven (hk : 2 ≤ k) (he : k%2 = 0) :
    Safe 2 k p ↔ p = k-1 := by
  constructor
  · intro s
    have eq : ∀ h : ℕ, p%2^h = (k-1)%2^h := by
      intro h
      induction h with
      | zero => simp [Nat.mod_one]
      | succ h ih =>
        rw [Nat.pow_succ]
        rcases extendBit (Nat.pow_pos (by decide)) ih with d|d
        · exact d
        · exact False.elim (s h ((evenClash hk he).mpr d))
    have hi : p+k < 2^(p+k) := Nat.lt_pow_self (by decide)
    have := eq (p+k)
    rwa [Nat.mod_eq_of_lt (by omega : p < 2^(p+k)),
      Nat.mod_eq_of_lt (by omega : k-1 < 2^(p+k))] at this
  · rintro rfl h hc
    have pos : 0 < 2^h := Nat.pow_pos (by decide)
    have e : (2^h+(k-1))%(2^h*2) = (0+(k-1))%(2^h*2) := by
      rw [Nat.add_comm,Nat.zero_add]; exact (evenClash hk he).mp hc
    have d := (cancelMod (by omega : 0 < 2^h*2) (k-1)).mp e
    rw [Nat.mod_eq_of_lt (by omega : 2^h < 2^h*2),Nat.zero_mod] at d
    omega

/-- Lemma 5.2(iii), odd arity. Even carries fail already at height zero. -/
theorem safeOdd (hk : 2 ≤ k) (ho : k%2 = 1) : Safe 2 k p ↔ p%2 = 1 := by
  constructor
  · intro s
    have nz : p%2 ≠ 0 := fun e => s 0 ((clashZero (by decide) hk).mpr e)
    omega
  · intro odd h hc
    obtain ⟨t,e⟩ := Nat.dvd_of_mod_eq_zero ((binaryClash hk).mp hc)
    have even : k-1 = 2*((k-1)/2) := by omega
    rw [even,Nat.mul_assoc,Nat.mul_comm (2^h) 2,Nat.mul_assoc] at e
    omega

end Audit.Digit
