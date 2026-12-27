import Extremal

/-! Arithmetic conventions in Theorem 1.1 and the interval consequence. -/
namespace Squares
variable {m d k : ℤ}

/-- The quotient in W is the ceiling of (k−3)/(m+d), also for k=2.
    The parity bit is unique and the division by 2 in B is exact. -/
theorem coefficientFormulas (p : Branch m d) (k : ℤ) :
    (W m d k-1)*(m+d) < k-3 ∧ k-3 ≤ W m d k*(m+d) ∧
    0 ≤ Z m d k ∧ Z m d k ≤ 1 ∧
    (∀ z : ℤ, 0 ≤ z → z ≤ 1 → 2 ∣ ((m+d)*W m d k+1-k-z) → z = Z m d k) ∧
    2*B m d k = k+1-(m-d)*W m d k-3*Z m d k := by
  unfold B Z W
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intros <;> norm_num at * <;> omega

/-- If the collision inequalities hold at c they hold throughout [2,c]. -/
theorem clearBelow {K : ℕ → Prop} {t b c : ℕ} (f : Family K t) (p : Branch m d)
    (hb : 2 ≤ b) (bc : b ≤ c) (h : Clear K m d c) : Clear K m d b := by
  intro n v fail
  have l := f.valid n v
  have pos : 0 < W m d n + Z m d n := by
    have ne : n ≠ 3 := fun e => f.three (e ▸ v)
    unfold Z W
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num <;> omega
  unfold Test at fail
  have bp : 0 ≤ B m d n := by
    by_contra q
    have := mul_nonpos_of_nonpos_of_nonneg (lt_of_not_ge q).le
      (show 0 ≤ (b:ℤ)-1 by omega)
    exact (not_lt_of_ge this) (pos.trans_le fail)
  exact h n v (le_trans fail (mul_le_mul_of_nonneg_left (by omega) bp))

/-- For any length set omitting 3, the threshold set is an integer interval,
    allowing the empty and unbounded cases. -/
theorem thresholdInterval {K : ℕ → Prop} {t a b c : ℕ} (f : Family K t)
    (l : Member K a) (u : Member K c) (ab : a ≤ b) (bc : b ≤ c) :
    Member K b := by
  have ha : 2 ≤ a := by obtain ⟨g,rfl,_⟩ := l; exact g.ha
  obtain ⟨m,d,p⟩ := chooseBranch K
  obtain ⟨r,w⟩ := (classification f p ha).mp l
  have z := ((classification f p (by omega : 2 ≤ c)).mp u).2
  have gaps := (checksIff.mp w).2
  exact (classification f p (by omega : 2 ≤ b)).mpr
    ⟨r,checksIff.mpr ⟨clearBelow f p.numbers.1 (by omega) bc (checksIff.mp z).1,
      fun i j h v => gapMono v ab (gaps i j h v)⟩⟩

/-- The first four numerical maxima in Corollary 8.3 at threshold two. -/
theorem firstMaxima :
    peak 2 0 = 25 ∧ peak 2 1 = 82 ∧ peak 2 2 = 281 ∧ peak 2 3 = 978 := by
  decide +kernel

end Squares
