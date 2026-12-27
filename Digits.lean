import Mover

/-! A digit is nonzero precisely if the remainder through it is at least
    its place value. This avoids a separate convention for leading zeros. -/
namespace Audit.Digit
variable {b k h j x : ℕ}

def rep (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => rep b h + b^h

def D (b h x : ℕ) := x < b^h ∧ ∀ i, i < h → b^i ≤ x % b^(i+1)

/-- A base-b repunit has the expected closed form without division. -/
theorem repId (hb : 2 ≤ b) (h : ℕ) : (b-1)*rep b h + 1 = b^h := by
  induction h with
  | zero => simp [rep]
  | succ h ih =>
    rw [rep, Nat.mul_add, Nat.add_right_comm, ih, Nat.pow_succ]
    have eq : b-1+1 = b := by omega
    nlinarith [congrArg (fun n : ℕ => n*b^h) eq]

/-- Repunits increase by a positive power at every height. -/
theorem repGe (hb : 2 ≤ b) (h : ℕ) : h ≤ rep b h := by
  induction h with
  | zero => omega
  | succ h ih =>
    rw [rep]
    have := Nat.pow_pos (show 0 < b by omega) (n:=h)
    omega

/-- The minimum digit word is strictly below the modulus. -/
theorem repLt (hb : 2 ≤ b) (h : ℕ) : rep b h < b^h := by
  have := Nat.mul_le_mul_right (rep b h) (show 1 ≤ b-1 by omega)
  rw [Nat.one_mul] at this
  have := repId hb h
  omega

/-- Compatibility of nested base powers. -/
theorem nested (b x : ℕ) {i j : ℕ} (ij : i ≤ j) : x % b^j % b^i = x % b^i :=
  Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow b ij)

/-- Inserting a nonzero leading digit preserves the lower digit constraints. -/
theorem leading {a d : ℕ} (ha : 1 ≤ a ∧ a < b) (hd : D b h d) :
    D b (h+1) (a*b^h+d) := by
  have top : a*b^h+d < b^(h+1) := by
    rw [Nat.pow_succ,Nat.mul_comm (b^h)]
    have := Nat.mul_le_mul_right (b^h) (show a+1 ≤ b by omega)
    rw [Nat.succ_mul] at this
    have := hd.1
    omega
  refine ⟨top,fun i hi => ?_⟩
  by_cases ih : i = h
  · subst i; rw [Nat.mod_eq_of_lt top]
    have := Nat.mul_le_mul_right (b^h) ha.1
    rw [Nat.one_mul] at this; omega
  rw [← nested b _ (show i+1 ≤ h by omega), Nat.add_comm,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd.1]
  exact hd.2 i (by omega)

/-- Sharp endpoints of the nonzero-word set. -/
theorem extremes (hb : 2 ≤ b) (h : ℕ) :
    D b h (rep b h) ∧ D b h (b^h-1) ∧ ∀ x, D b h x → rep b h ≤ x := by
  induction h with
  | zero => simp [rep,D]
  | succ h ih =>
    have p : 0 < b^h := by have := repLt hb h; omega
    refine ⟨?_,?_,?_⟩
    · have h1 := leading (a:=1) (by omega) ih.1
      rw [rep,Nat.add_comm (rep b h)]
      simpa using h1
    · have h2 := leading (a:=b-1) (by omega) ih.2.1
      have eq : (b-1)*b^h + (b^h-1) = b^(h+1)-1 := by
        rw [Nat.sub_mul,Nat.one_mul,Nat.pow_succ,Nat.mul_comm b]
        have := Nat.mul_le_mul_left (b^h) (show 1 ≤ b by omega)
        rw [Nat.mul_one] at this; omega
      rwa [eq] at h2
    · intro x dx
      have lo := dx.2 h (by omega)
      rw [Nat.mod_eq_of_lt dx.1] at lo
      have rem : D b h (x % b^h) := by
        refine ⟨Nat.mod_lt _ p,fun i hi => ?_⟩
        rw [nested _ _ (by omega)]
        exact dx.2 _ (by omega)
      have := ih.2.2 _ rem
      have z := Nat.mod_add_div x (b^h)
      have dp := Nat.div_pos lo p
      have u := Nat.mul_le_mul_left (b^h) dp
      rw [Nat.mul_one] at u
      rw [rep]; omega

/-- The earliest zero digit exists, including for a word of all nonzero digits. -/
theorem existsZero (hb : 2 ≤ b) (j : ℕ) : ∃ h : ℕ, j % b^(h+1) < b^h := by
  exact ⟨j,lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_pow_self hb)⟩

noncomputable def run (b j : ℕ) :=
  if hb : 2 ≤ b then Nat.find (existsZero hb j) else 0

/-- A word has at least h final nonzero digits iff its low h digits belong to D. -/
theorem runGe (hb : 2 ≤ b) : h ≤ run b j ↔ D b h (j % b^h) := by
  rw [run,dif_pos hb]
  constructor
  · intro p
    refine ⟨Nat.mod_lt _ (by have := repLt hb h; omega),fun i hi => ?_⟩
    rw [nested _ _ (by omega)]
    exact Nat.le_of_not_gt (fun q => by have := Nat.find_min' (existsZero hb j) q; omega)
  · intro p
    by_contra hn
    have hx := p.2 _ (show Nat.find (existsZero hb j) < h by omega)
    rw [nested _ _ (by omega)] at hx
    exact Nat.not_lt_of_ge hx (Nat.find_spec (existsZero hb j))

/-- Exact run length is determined by the low h+1 digits. -/
theorem runEq (hb : 2 ≤ b) : run b j = h ↔ D b h (j % b^(h+1)) := by
  have aux : run b j = h ↔ h ≤ run b j ∧ j % b^(h+1) < b^h := by
    rw [run,dif_pos hb]
    constructor
    · intro p; subst h; exact ⟨by omega,Nat.find_spec (existsZero hb j)⟩
    · rintro ⟨p,q⟩
      exact Nat.le_antisymm (Nat.find_min' (existsZero hb j) q) p
  rw [aux,runGe hb]
  constructor
  · rintro ⟨p,q⟩
    rwa [← nested b j (show h ≤ h+1 by omega),Nat.mod_eq_of_lt q] at p
  · intro p
    rw [← nested b j (show h ≤ h+1 by omega),Nat.mod_eq_of_lt p.1]
    exact ⟨p,p.1⟩

/-- The one-digit repunit step can also be taken at the low end. -/
theorem repStep (hb : 2 ≤ b) (h : ℕ) : rep b (h+1) = b*rep b h+1 := by
  have eq := repId hb h
  rw [Nat.sub_mul,Nat.one_mul] at eq
  have le := Nat.mul_le_mul_right (rep b h) (show 1 ≤ b by omega)
  rw [Nat.one_mul] at le
  rw [rep]; omega
end Audit.Digit
