import Digits

/-! Paper: "Who splits the heap? A three-value theorem and an inverse digit theorem".
    Lemma 5.1 (sumsets of nonzero-digit blocks), both identities:

      kD_h        = [k S_h, k(b^h - 1)],
      D_h - k D_h = [S_h - k(b^h - 1), b^h - 1 - k S_h],

    for all integers b ≥ 2, k ≥ 2, h ≥ 0, including b = 2 and h = 0.

    Notation. `D b h` is D_h (the integers in [0, b^h - 1] whose h lowest base-b digits
    are all nonzero, with D_0 = {0}), `rep b h` is S_h = 1 + b + ... + b^(h-1) (with
    S_0 = 0), and `SumOf (D b h) k x` says that x is a sum of exactly k elements of D_h
    (repetitions allowed), i.e. x ∈ kD_h. In the first identity b^h - 1 is natural
    subtraction, which is exact because b^h ≥ 1. The second identity is stated over ℤ,
    and the differences d - y are taken in ℤ, so no negative value is truncated.

    The proof is by induction on h. As in the paper, the step appends a nonzero units
    digit (b·D_h + [1,b-1] ⊆ D_{h+1}, `trailing`). Instead of the paper's union of
    overlapping intervals, an explicit quotient and remainder by b select the k summands,
    and `Audit.blend` assembles them. The same argument covers b = 2 and h = 0, which the
    paper treats separately; `heightZero`, `baseTwo` and `sumsetBaseTwo` record those
    special cases explicitly. -/
namespace Audit.Digit
variable {b k : ℕ}

/-- Appending a nonzero units digit a ∈ [1,b-1] to a word d ∈ D_h gives d·b + a ∈ D_{h+1}.
    This is the inclusion b·D_h + [1,b-1] ⊆ D_{h+1} used in the proof of Lemma 5.1. -/
theorem trailing {h d a : ℕ} (ha : 1 ≤ a ∧ a < b) (hd : D b h d) : D b (h+1) (d*b+a) := by
  have hb : 0 < b := by omega
  -- Reduction modulo m·b keeps the units digit and reduces the rest modulo m.
  have key : ∀ m, 0 < m → (d*b+a) % (m*b) = (d % m)*b + a := by
    intro m hm
    have hlt : (d % m)*b + a < m*b := by
      have h1 := Nat.mod_lt d hm
      have h2 := Nat.mul_le_mul_right b (show d % m + 1 ≤ m by omega)
      rw [Nat.succ_mul] at h2
      omega
    have eq : d*b + a = (d % m)*b + a + (m*b)*(d/m) := by
      have h3 := Nat.mod_add_div d m
      calc d*b + a = (d % m + m*(d/m))*b + a := by rw [h3]
        _ = (d % m)*b + a + (m*b)*(d/m) := by ring
    rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  refine ⟨?_, fun i hi => ?_⟩
  · have h1 := hd.1
    have h2 := Nat.mul_le_mul_right b (show d + 1 ≤ b^h by omega)
    rw [Nat.succ_mul] at h2
    rw [Nat.pow_succ]
    omega
  · cases i with
    | zero =>
      rw [pow_zero, zero_add, pow_one, Nat.mul_comm d b, Nat.mul_add_mod,
        Nat.mod_eq_of_lt ha.2]
      exact ha.1
    | succ j =>
      have e1 : b^(j+1+1) = b^(j+1)*b := Nat.pow_succ b (j+1)
      have e2 : b^(j+1) = b^j*b := Nat.pow_succ b j
      rw [e1, key _ (Nat.pow_pos hb)]
      have h1 := Nat.mul_le_mul_right b (hd.2 j (by omega))
      calc b^(j+1) = b^j*b := e2
        _ ≤ d % b^(j+1) * b := h1
        _ ≤ d % b^(j+1) * b + a := Nat.le_add_right _ _

/-- The paper's closed form S_h = (b^h - 1)/(b - 1) for the repunit `rep b h`. -/
theorem repDiv (hb : 2 ≤ b) (h : ℕ) : rep b h = (b^h - 1)/(b - 1) := by
  have id := repId hb h
  rw [show b^h - 1 = (b-1)*rep b h by omega, Nat.mul_div_cancel_left _ (by omega)]

/-- Lemma 5.1, (5.1), filling direction: every integer x with k S_h ≤ x ≤ k(b^h-1) is a
    sum of exactly k elements of D_h. Induction on h: write x = u·b + j with
    u ∈ [k S_h, k(b^h-1)] (induction hypothesis) and j ∈ [k, k(b-1)] (a sum of k nonzero
    digits, by `Audit.interval`), then combine the summands slotwise with `Audit.blend`
    and `trailing`. For b ≥ 3 the choice u = min(k(b^h-1), ⌊(x-k)/b⌋) works because
    k + (b-1) ≤ k(b-1); for b = 2 the interval is the single point k(2^h-1). -/
theorem sumsetFill (hb : 2 ≤ b) (hk : 2 ≤ k) (h : ℕ) :
    ∀ x, k * rep b h ≤ x → x ≤ k * (b^h - 1) → SumOf (D b h) k x := by
  induction h with
  | zero =>
    -- h = 0: D_0 = {0} and the interval is {0}.
    intro x _ hi
    have hx : x = 0 := by simpa using hi
    subst hx
    refine interval (l:=0) (u:=0) (fun i _ hi0 => ?_) k 0 (by simp) (by simp)
    obtain rfl : i = 0 := by omega
    exact ⟨by simp, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ h ih =>
    intro x lo hi
    have hb0 : 0 < b := by omega
    have hP : 0 < b^h := Nat.pow_pos hb0
    have id := repId hb h
    have lt := repLt hb h
    rw [repStep hb h] at lo
    rw [Nat.pow_succ] at hi
    -- Rewrite both endpoints in terms of L = k S_h and U = k(b^h-1).
    have lo' : b*(k*rep b h) + k ≤ x := by
      have e : k*(b*rep b h+1) = b*(k*rep b h) + k := by ring
      omega
    have hi' : x ≤ b*(k*(b^h-1)) + k*(b-1) := by
      have e : k*(b^h*b-1) = b*(k*(b^h-1)) + k*(b-1) := by
        have h1 : 1 ≤ b^h*b := Nat.mul_pos hP hb0
        zify [h1, hP, hb0]
        ring
      omega
    have hLU : k*rep b h ≤ k*(b^h-1) := Nat.mul_le_mul_left k (by omega)
    -- The k low digits: any j ∈ [k, k(b-1)] is a sum of k digits from [1,b-1].
    have digits : ∀ j, k ≤ j → j ≤ k*(b-1) → SumOf (fun a => 1 ≤ a ∧ a < b) k j :=
      fun j j1 j2 => interval (l:=1) (u:=b-1) (fun i i1 i2 => ⟨i1, by omega⟩) k j
        (by omega) j2
    have glue : ∀ u j, k*rep b h ≤ u → u ≤ k*(b^h-1) → k ≤ j → j ≤ k*(b-1) →
        SumOf (D b (h+1)) k (u*b+j) := fun u j u1 u2 j1 j2 =>
      blend (P:=D b h) (Q:=fun a => 1 ≤ a ∧ a < b) (fun _ _ hi hj => trailing hj hi)
        (ih u u1 u2) (digits j j1 j2)
    -- Division with remainder of x - k by b.
    have qr := Nat.div_add_mod (x-k) b
    have rb := Nat.mod_lt (x-k) hb0
    have Lq : k*rep b h ≤ (x-k)/b := (Nat.le_div_iff_mul_le hb0).2 (by
      have e : k*rep b h*b = b*(k*rep b h) := Nat.mul_comm _ _
      omega)
    by_cases hq : (x-k)/b ≤ k*(b^h-1)
    · -- u = ⌊(x-k)/b⌋ and j = k + (x-k) mod b.
      have hj : k + (x-k) % b ≤ k*(b-1) := by
        rcases (show b = 2 ∨ 3 ≤ b by omega) with rfl | b3
        · -- b = 2: S_h = 2^h - 1, so x = 2k(2^h-1) + k and the remainder is zero.
          have hS : rep 2 h = 2^h - 1 := by omega
          rw [hS] at lo' Lq
          omega
        · have e : k*(b-1) = k*(b-2) + k := by
            rw [← Nat.mul_succ]; congr 1; omega
          have m2 := Nat.mul_le_mul_right (b-2) hk
          omega
      have hx : x = (x-k)/b*b + (k + (x-k) % b) := by
        have e : (x-k)/b*b = b*((x-k)/b) := Nat.mul_comm _ _
        omega
      rw [hx]
      exact glue _ _ Lq hq (by omega) hj
    · -- u = k(b^h-1) and j = x - u·b.
      have m := Nat.mul_le_mul_left b (show k*(b^h-1) + 1 ≤ (x-k)/b by omega)
      rw [Nat.mul_succ] at m
      have hx : x = k*(b^h-1)*b + (x - k*(b^h-1)*b) := by
        have e : k*(b^h-1)*b = b*(k*(b^h-1)) := Nat.mul_comm _ _
        omega
      rw [hx]
      have e : k*(b^h-1)*b = b*(k*(b^h-1)) := Nat.mul_comm _ _
      exact glue _ _ hLU le_rfl (by omega) (by omega)

/-- Lemma 5.1, identity (5.1): kD_h = [k S_h, k(b^h-1)] for all b ≥ 2, k ≥ 2, h ≥ 0.
    A natural number x is a sum of exactly k elements of D_h if and only if
    k S_h ≤ x ≤ k(b^h-1). The inclusion ⊆ uses `Audit.sumBounds` with the sharp endpoints
    of `Audit.Digit.extremes`; the inclusion ⊇ is `sumsetFill`. -/
theorem sumsetDigits (hb : 2 ≤ b) (hk : 2 ≤ k) (h x : ℕ) :
    SumOf (D b h) k x ↔ k * rep b h ≤ x ∧ x ≤ k * (b^h - 1) := by
  constructor
  · intro s
    exact sumBounds s (fun i _ hi => ⟨(extremes hb h).2.2 i hi, by have := hi.1; omega⟩)
  · rintro ⟨lo, hi⟩
    exact sumsetFill hb hk h x lo hi

/-- Lemma 5.1, identity (5.1), as an equality of sets: kD_h = [k S_h, k(b^h-1)]. -/
theorem sumsetDigitsSet (hb : 2 ≤ b) (hk : 2 ≤ k) (h : ℕ) :
    {x | SumOf (D b h) k x} = Set.Icc (k * rep b h) (k * (b^h - 1)) := by
  ext x
  exact sumsetDigits hb hk h x

/-- Lemma 5.1, identity (5.2), over ℤ: D_h - kD_h = [S_h - k(b^h-1), b^h - 1 - k S_h]
    for all b ≥ 2, k ≥ 2, h ≥ 0. An integer z equals d - y for some d ∈ D_h and some
    y ∈ kD_h if and only if it lies in the stated interval. The difference is taken in ℤ.
    As in the paper, the left side contains S_h - kD_h and (b^h-1) - kD_h, which are
    intervals by (5.1); they overlap, and their union is the stated interval. -/
theorem diffDigits (hb : 2 ≤ b) (hk : 2 ≤ k) (h : ℕ) (z : ℤ) :
    (∃ d y : ℕ, D b h d ∧ SumOf (D b h) k y ∧ z = (d:ℤ) - (y:ℤ)) ↔
      (rep b h : ℤ) - (k:ℤ) * ((b:ℤ)^h - 1) ≤ z ∧
        z ≤ ((b:ℤ)^h - 1) - (k:ℤ) * (rep b h : ℤ) := by
  have hP : 1 ≤ b^h := Nat.one_le_pow _ _ (by omega)
  have ex := extremes hb h
  have hSQ : rep b h ≤ b^h - 1 := by have := repLt hb h; omega
  -- Work with Q = b^h - 1 as a natural number; its cast is the integer b^h - 1.
  have cQ : ((b^h - 1 : ℕ) : ℤ) = (b:ℤ)^h - 1 := by
    rw [Nat.cast_sub hP, Nat.cast_pow, Nat.cast_one]
  rw [← cQ, show (k:ℤ) * ((b^h - 1 : ℕ) : ℤ) = ((k*(b^h - 1) : ℕ) : ℤ) by push_cast; ring,
    show (k:ℤ) * (rep b h : ℤ) = ((k*rep b h : ℕ) : ℤ) by push_cast; ring]
  -- k(Q - S) ≥ Q - S, the overlap of the two pieces.
  have split : k*(b^h - 1) = k*(b^h - 1 - rep b h) + k*rep b h := by
    rw [← Nat.mul_add]; congr 1; omega
  have grow : b^h - 1 - rep b h ≤ k*(b^h - 1 - rep b h) := Nat.le_mul_of_pos_left _ (by omega)
  constructor
  · rintro ⟨d, y, hd, hy, rfl⟩
    have b1 := (sumsetDigits hb hk h y).1 hy
    have dl := ex.2.2 d hd
    have du : d < b^h := hd.1
    omega
  · rintro ⟨lo, hi⟩
    by_cases low : z ≤ (rep b h : ℤ) - ((k*rep b h : ℕ) : ℤ)
    · -- d = S_h and y = S_h - z.
      refine ⟨rep b h, ((rep b h : ℤ) - z).toNat, ex.1, ?_, by omega⟩
      exact (sumsetDigits hb hk h _).2 ⟨by omega, by omega⟩
    · -- d = b^h - 1 and y = b^h - 1 - z.
      refine ⟨b^h - 1, (((b^h - 1 : ℕ) : ℤ) - z).toNat, ex.2.1, ?_, by omega⟩
      exact (sumsetDigits hb hk h _).2 ⟨by omega, by omega⟩

/-- Lemma 5.1, identity (5.2), as an equality of subsets of ℤ:
    D_h - kD_h = [S_h - k(b^h-1), b^h - 1 - k S_h]. -/
theorem diffDigitsSet (hb : 2 ≤ b) (hk : 2 ≤ k) (h : ℕ) :
    {z : ℤ | ∃ d y : ℕ, D b h d ∧ SumOf (D b h) k y ∧ z = (d:ℤ) - (y:ℤ)} =
      Set.Icc ((rep b h : ℤ) - (k:ℤ) * ((b:ℤ)^h - 1))
        (((b:ℤ)^h - 1) - (k:ℤ) * (rep b h : ℤ)) := by
  ext z
  exact diffDigits hb hk h z

/-- Lemma 5.1, special case h = 0 (stated in the paper's proof): D_0 = {0}. -/
theorem heightZero (x : ℕ) : D b 0 x ↔ x = 0 := by
  constructor
  · intro hx; have := hx.1; simp at this; exact this
  · rintro rfl; exact ⟨by simp, fun j hj => absurd hj (Nat.not_lt_zero _)⟩

/-- Lemma 5.1, special case b = 2 (stated in the paper's proof): D_h = {2^h - 1}. -/
theorem baseTwo (h x : ℕ) : D 2 h x ↔ x = 2^h - 1 := by
  have ex := extremes (le_refl 2) h
  have id := repId (le_refl 2) h
  constructor
  · intro hx
    have := ex.2.2 x hx
    have := hx.1
    omega
  · rintro rfl; exact ex.2.1

/-- Lemma 5.1, identity (5.1) for b = 2: kD_h = {k(2^h - 1)}. -/
theorem sumsetBaseTwo (hk : 2 ≤ k) (h x : ℕ) :
    SumOf (D 2 h) k x ↔ x = k * (2^h - 1) := by
  have id := repId (le_refl 2) h
  rw [sumsetDigits (le_refl 2) hk h x, show rep 2 h = 2^h - 1 by omega]
  omega

end Audit.Digit
