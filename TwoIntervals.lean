import StripPeriod

/-! Both directions of the two-interval classification. -/
namespace Strips
open Audit Audit.Greedy
variable {K : ℕ → Prop} {a t u n k : ℕ}

/-- Only pairs consecutive within the longer lengths are tested. -/
def Links (K : ℕ → Prop) (u a : ℕ) :=
  ∀ i j, u ≤ i → Squares.Consecutive K i j → j*a ≤ i*(5*a-2)+1

/-- The large-length sumsets cover the interval between the extreme
endpoints. This also handles a singleton set of large lengths. -/
theorem coverLong (f : Family K u t) (ha : 2 ≤ a) (z : Links K u a)
    (hk : K k) (l : u ≤ k) (lo : u*a ≤ n) (hi : n ≤ k*(5*a-2)) :
    Excluded K (Base a) n := by
  have hu := f.low
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases b : k*a ≤ n
    · exact ⟨k,hk,(many ha (by omega)).mpr ⟨b,hi⟩⟩
    have neq : u ≠ k := fun e => b (e ▸ lo)
    obtain ⟨r,w,p,v,c⟩ := Squares.previous f.first (show u < k by omega)
    have := z r k p ⟨w,hk,v,c⟩
    exact ih r v w p (by omega)

/-- If the shortest long sum starts too late, 7a-2 is uncovered. -/
theorem firstNecessary (f : Family K u t) (ha : 2 ≤ a) (eq : W K a = Copies a t) :
    u = 5 ∨ u = 6 := by
  have := f.bounds
  by_contra bad
  have ht := Nat.mul_le_mul_right (5*a-2) (show 5 ≤ t by omega)
  obtain ⟨j,w,s⟩ := (firstPeriod f ha).mp eq (7*a-2) (by omega) (by omega)
    (by unfold Base; omega)
  rcases f.range j w with rfl|r
  · have := (pairs ha).mp s
    omega
  have := ((many ha (by omega)).mp s).1
  have := Nat.mul_le_mul_right a (show 7 ≤ j by omega)
  omega

/-- A missing link leaves the successor of the shorter sumset uncovered. -/
theorem linksNecessary (f : Family K u t) (ha : 2 ≤ a) (eq : W K a = Copies a t) :
    Links K u a := by
  intro i j hu v
  obtain ⟨_,b,lt,skip⟩ := v
  have := f.low
  have := Nat.mul_le_mul_right (5*a-2) (show 5 ≤ i by omega)
  have := Nat.mul_le_mul_right a (f.bounds.2.2 _ b).2
  have := Nat.mul_le_mul_left t (show a ≤ 5*a-2 by omega)
  by_contra bad
  obtain ⟨q,r,s⟩ := (firstPeriod f ha).mp eq (i*(5*a-2)+1) (by omega) (by omega)
    (by unfold Base; omega)
  have := sumBounds s (fun _ _ w => limits ha w)
  by_cases l : q ≤ i
  · have := Nat.mul_le_mul_right (5*a-2) l
    omega
  have h : j ≤ q := by
    by_contra p
    exact skip q (by omega) (by omega) r
  have := Nat.mul_le_mul_right a h
  omega

/-- Proposition 9.3, equivalence for a fixed threshold. -/
theorem criterion (f : Family K u t) (ha : 2 ≤ a) :
    W K a = Copies a t ↔ (u = 5 ∨ u = 6) ∧ Links K u a := by
  constructor
  · exact fun h => ⟨firstNecessary f ha h,linksNecessary f ha h⟩
  rintro ⟨h,z⟩
  apply (firstPeriod f ha).mpr
  intro x lo hi hole
  unfold Base at hole
  by_cases l : u*a ≤ x
  · exact coverLong f ha z f.last f.bounds.2.1 l hi
  refine ⟨2,f.two,(pairs ha).mpr ?_⟩
  rcases h with rfl|rfl <;> omega

/-- Covering the first two runs with a period of this length gives the
least eventual period. Any later start is allowed for the competitor. -/
theorem least (f : Family K u t) (ha : 2 ≤ a) (eq : W K a = Copies a t) :
    0 < width a t ∧ (∀ n, a ≤ n → (W K a n ↔ W K a (n+width a t))) ∧
    ∀ d N, 0 < d → (∀ n, N ≤ n → (W K a n ↔ W K a (n+d))) → width a t ≤ d := by
  have := f.bounds
  have ht : 5 ≤ t := by omega
  have hw := widthSpec ha ht
  rw [eq,translates ha ht]
  refine ⟨by omega,?_,?_⟩
  · intro n h
    simp only [Periodic,Nat.add_mod_right,h,show a ≤ n+width a t by omega]
  intro d N pos rep
  by_contra bad
  have nN : N ≤ N*width a t := by
    simpa using Nat.mul_le_mul_left N (show 1 ≤ width a t by omega)
  have shift : ∀ x, Base a x → Base a ((x+d)%width a t) := by
    intro x b
    have := limits ha b
    have e : Periodic a (width a t) (Base a) (x+N*width a t) :=
      ⟨by omega,by rwa [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt
          (show x < width a t by omega)]⟩
    have h := ((rep _ (by omega)).mp e).2
    rwa [Nat.add_right_comm,Nat.add_mul_mod_self_right] at h
  by_cases c : 5*a-2+d < width a t
  · have v := shift (5*a-2) (by unfold Base; omega)
    rw [Nat.mod_eq_of_lt c] at v
    unfold Base at v
    omega
  have z : Periodic a (width a t) (Base a) (a+d) :=
    ⟨by omega,shift a (by unfold Base; omega)⟩
  have v := (baseIff ha ht (by omega : a+d < a+width a t)).mp z
  unfold Base at v
  omega

end Strips
