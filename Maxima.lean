import SharpCutoff

/-! Integer recurrence and ordered enumerations for Corollary 8.3. -/
namespace Squares

/-- Ceiling of n/a for a positive denominator. -/
def ceiling (n a : ℤ) := -((-n)/a)

/-- peak a j is T_{6+j}. Positivity below ensures all conversions are exact. -/
def peak (a : ℕ) : ℕ → ℕ
  | 0 => (28-ceiling 6 a).toNat
  | j+1 => let k : ℤ := peak a j
           (4*k-6-ceiling (k-1) a).toNat

variable {K : ℕ → Prop} {a n i j : ℕ}

/-- The recurrence implements the upper endpoint of a single gap test. -/
theorem gapFloor {x y c : ℤ} (ha : 0 < x) (u : ℤ) :
    u ≤ y-ceiling c x ↔ u*x ≤ y*x-c := by
  unfold ceiling
  rw [sub_neg_eq_add,← sub_le_iff_le_add',Int.le_ediv_iff_mul_le ha]
  constructor <;> intro w <;> linarith only [w]

/-- T₆ is the largest successor of 8 when 7 is present. -/
theorem firstPeak (ha : 2 ≤ a) : 25 ≤ peak a 0 ∧
    ∀ u : ℤ, u ≤ peak a 0 ↔ u*a ≤ G 8 a+2*a+1 := by
  have ap : 0 < (a:ℤ) := by omega
  have lo := (gapFloor (y:=28) (c:=6) ap 25).mpr (by omega)
  rw [peak]
  refine ⟨by omega,?_⟩
  intro u
  rw [Int.toNat_of_nonneg (by omega),gapFloor ap]
  unfold G; constructor <;> intro h <;> linarith only [h]

/-- Each later maximum is at least two larger and saturates the
    integer successor bound with no predecessor length. -/
theorem peakStep (ha : 2 ≤ a) (j : ℕ) :
    25 ≤ peak a j ∧ peak a j+2 ≤ peak a (j+1) ∧
    ∀ u : ℤ, u ≤ peak a (j+1) ↔ u*a ≤ G (peak a j) a := by
  have inc (k : ℤ) (l : 25 ≤ k) :
      k+2 ≤ 4*k-6-ceiling (k-1) a := by
    rw [gapFloor (by omega : 0 < (a:ℤ))]
    have z := mul_le_mul_of_nonneg_left (show 2 ≤ (a:ℤ) by omega)
      (show 0 ≤ 3*k-8 by omega)
    linarith only [l,z]
  have low (r : ℕ) : 25 ≤ peak a r := by
    induction r with
    | zero => exact (firstPeak ha).1
    | succ r ih =>
      have := inc (peak a r) (by omega)
      rw [peak]; omega
  have b := low j
  have w := inc (peak a j) (by omega)
  simp only [peak]
  refine ⟨b,by omega,?_⟩
  intro u
  rw [Int.toNat_of_nonneg (by omega),gapFloor (by omega : 0 < (a:ℤ))]
  rfl

/-- Even nonconsecutive peak values are separated by at least two. -/
theorem peakSep (ha : 2 ≤ a) (h : i < j) : peak a i+2 ≤ peak a j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have := (peakStep ha j).2.1
    by_cases e : i = j
    · rwa [e]
    have := ih (by omega); omega

/-- An increasing enumeration of a finite set of exactly n lengths. -/
structure Ordered (K : ℕ → Prop) (n : ℕ) (f : ℕ → ℕ) : Prop where
  strict : ∀ i j, i < j → j < n → f i < f j
  image : ∀ k, K k ↔ ∃ i, i < n ∧ f i = k

def Sized (K : ℕ → Prop) (n : ℕ) := ∃ f, Ordered K n f

/-- Adjacent ranks give consecutive allowed lengths. -/
theorem Ordered.adjacent {f : ℕ → ℕ} (u : Ordered K n f) (l : i+1 < n) :
    Consecutive K (f i) (f (i+1)) := by
  refine ⟨(u.image _).mpr ⟨i,by omega,rfl⟩,(u.image _).mpr ⟨i+1,l,rfl⟩,
    u.strict _ _ (by omega) l,?_⟩
  intro z lo hi v
  obtain ⟨j,b,rfl⟩ := (u.image z).mp v
  rcases Nat.lt_trichotomy j i with e|rfl|e
  · have := u.strict j i e (by omega); omega
  · omega
  by_cases w : j = i+1
  · rw [w] at hi; omega
  have := u.strict (i+1) j (by omega) b; omega

end Squares
