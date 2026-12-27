import Carry

/-! A finite wrap-count test and exclusion of all outer arities. -/
namespace Audit.Digit
variable {b k p h : ℕ}

/-- The sum interval and the translated word interval meet after t wraps. -/
def Window (b k p h t : ℕ) :=
  t*b^(h+1)+rep b h ≤ p+k*(b^h-1) ∧ p+k*rep b h ≤ t*b^(h+1)+(b^h-1)

/-- The difference identity makes this interval test exact even for sparse D_h. -/
theorem clashWindow (hb : 2 ≤ b) (hk : 2 ≤ k) :
    Clash b k p h ↔ ∃ t, Window b k p h t := by
  have pos : 1 ≤ b^h := by have := repLt hb h; omega
  constructor
  · rintro ⟨y,hy,d⟩
    have low := (extremes hb h).2.2 _ d
    have high := d.1
    have bounds := (sumsetDigits hb hk h y).mp hy
    have e := Nat.div_add_mod (y+p) (b^(h+1))
    rw [Nat.mul_comm] at e
    exact ⟨(y+p)/b^(h+1),by unfold Window; omega⟩
  · rintro ⟨t,l,u⟩
    have lo : (↑(t*b^(h+1)+rep b h) : ℤ) ≤ ↑(p+k*(b^h-1)) := by omega
    have hi : (↑(p+k*rep b h) : ℤ) ≤ ↑(t*b^(h+1)+(b^h-1)) := by omega
    push_cast [Nat.cast_sub pos] at lo hi
    obtain ⟨d,y,hd,hy,eq⟩ := (diffDigits hb hk h ((p:ℤ) - ↑(t*b^(h+1)))).mpr (by
      push_cast; constructor <;> linarith)
    have e : y+p = d+t*b^(h+1) := by omega
    have lt := Nat.lt_of_lt_of_le hd.1 (Nat.pow_le_pow_right (by omega) (Nat.le_succ h))
    exact ⟨y,hy,by rw [e,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lt]; exact hd⟩

/-- At height zero precisely the multiples of b are forbidden. -/
theorem clashZero (hb : 2 ≤ b) (hk : 2 ≤ k) :
    Clash b k p 0 ↔ p % b = 0 := by
  simp [Clash,sumsetDigits hb hk,heightZero,rep]

/-- Small arities collide without wrapping. Height p suffices. -/
theorem smallClash (hb : 2 ≤ b) (hk : 2 ≤ k) (small : k+2 ≤ b) (p : ℕ) :
    Clash b k p p := by
  refine (clashWindow hb hk).mpr ⟨0,?_⟩
  have := repGe hb p
  have := repId hb p
  have d := Nat.mul_le_mul_right (rep b p) (show k+1 ≤ b-1 by omega)
  rw [Nat.succ_mul] at d
  have v := Nat.mul_le_mul_right (b^p-1) (show 1 ≤ k by omega)
  rw [Nat.one_mul] at v
  simp only [Window,Nat.zero_mul,Nat.zero_add]
  omega

/-- Large arities collide at height p+tb for t = floor((k-1)/b).
    This replaces the asymptotic argument by a finite witness. -/
theorem largeClash (hb : 3 ≤ b) (large : b < k) (p : ℕ) :
    ∃ h, Clash b k p h := by
  let t := (k-1)/b
  have lo : 1 ≤ t := Nat.div_pos (by omega) (by omega)
  have a : t*b+1 ≤ k := by
    have := Nat.div_mul_le_self (k-1) b
    unfold t; omega
  have d : k ≤ t*b+b := by
    have eq := Nat.mod_add_div (k-1) b
    rw [Nat.mul_comm] at eq
    have := Nat.mod_lt (k-1) (show 0 < b by omega)
    unfold t; omega
  let h := p+t*b
  have hb' : 2 ≤ b := by omega
  have e := repId hb' h
  have g := repGe hb' h
  have m : b ≤ t*b := by simpa using Nat.mul_le_mul_right b lo
  have u := Nat.mul_le_mul_right (rep b h) (show 2 ≤ b-1 by omega)
  have v : t*b + b ≤ t*b*(b-1) := by
    have := Nat.mul_le_mul_left (t*b) (show 2 ≤ b-1 by omega)
    omega
  have z := Nat.mul_le_mul_right (rep b h) (Nat.le_trans d v)
  rw [Nat.mul_assoc] at z
  have x := Nat.mul_le_mul_right (b^h-1) a
  rw [Nat.succ_mul] at x
  have form : t*b*b^h = t*b*(b^h-1)+t*b := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ b^h)]
  have form' : t*b*b^h = t*b*((b-1)*rep b h)+t*b := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,e]
  refine ⟨h,(clashWindow hb' (by omega)).mpr ⟨t,?_⟩⟩
  have pow : t*b^(h+1) = t*b*b^h := by rw [Nat.pow_succ, Nat.mul_comm (b^h),Nat.mul_assoc]
  unfold Window
  rw [pow]
  have hh : h = p+t*b := rfl
  omega

/-- Only the two central arities can be safe. -/
theorem safeArity (hb : 3 ≤ b) (hk : 2 ≤ k) (hs : Safe b k p) :
    k = b-1 ∨ k = b := by
  by_cases a : k+2 ≤ b
  · exact False.elim (hs p (smallClash (by omega) hk a p))
  by_cases d : b < k
  · obtain ⟨h,hc⟩ := largeClash hb d p
    exact False.elim (hs h hc)
  omega

/-- Arithmetic of the two central arities. -/
theorem central (hb : 2 ≤ b) (h : ℕ) :
    b*(b^h-1)+b = b^(h+1) ∧ b*rep b h = b^h-1+rep b h ∧
    (b-1)*(b^h-1)+(b^h-1) = b*(b^h-1) := by
  have pos := repLt hb h
  have e := repId hb h
  have u : b-1+1 = b := by omega
  have m := congrArg (fun a => a*rep b h) u
  have n := congrArg (fun a => a*(b^h-1)) u
  simp only [Nat.add_mul,Nat.one_mul] at m n
  refine ⟨?_,by omega,n⟩
  rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ b^h),
    Nat.pow_succ,Nat.mul_comm]

/-- For arity b the forbidden interval leaves a gap at both ends. -/
theorem fullWindow (hb : 2 ≤ b) (t : ℕ) :
    Window b b p h t ↔
      t*b^(h+1)+rep b h+b ≤ p+b^(h+1) ∧ p+rep b h ≤ t*b^(h+1) := by
  have := central hb h
  unfold Window
  omega

/-- Consecutive forbidden intervals cover every carry above b. -/
theorem largeFull (hb : 3 ≤ b) (hp : b < p) : ¬Safe b b p := by
  intro hs
  have hb' : 2 ≤ b := by omega
  have step : ∀ h, 1 ≤ h → b+rep b h ≤ p → b^(h+1) < p+rep b h := by
    intro h _ l
    by_contra hn
    exact hs h ((clashWindow hb' hb').mpr ⟨1,(fullWindow hb' 1).mpr
      (by rw [Nat.one_mul]; omega)⟩)
  have low : ∀ h, b+rep b (h+1) ≤ p := by
    intro h
    induction h with
    | zero => simpa [rep] using (show b+1 ≤ p by omega)
    | succ h ih =>
      have high := step (h+1) (by omega) ih
      have s := repId hb' (h+1)
      have := Nat.mul_le_mul_right (rep b (h+1)) (show 2 ≤ b-1 by omega)
      have pow : b ≤ b^(h+1) := by
        simpa using (Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ h+1 by omega))
      have m := Nat.mul_le_mul_left (b^(h+1)) hb
      rw [Nat.pow_succ b (h+1)] at high
      rw [rep]
      omega
  have := low p
  have := repGe hb' (p+1)
  omega

/-- At arity b the complete safe range is [1,b-1]. -/
theorem safeFull (hb : 3 ≤ b) : Safe b b p ↔ 1 ≤ p ∧ p < b := by
  have d : 2 ≤ b := by omega
  constructor
  · intro s
    have nz : p % b ≠ 0 := fun e => s 0 ((clashZero d d).mpr e)
    have u : p ≤ b := Nat.le_of_not_gt (fun e => largeFull hb e s)
    by_cases e : p = b
    · subst p; simp at nz
    rw [Nat.mod_eq_of_lt (by omega : p < b)] at nz
    omega
  · rintro ⟨l,u⟩ h hc
    obtain ⟨t,w⟩ := (clashWindow d d).mp hc
    have := (fullWindow d t).mp w
    cases t with
    | zero => simp at this; omega
    | succ t => rw [Nat.succ_mul] at this; omega

end Audit.Digit
