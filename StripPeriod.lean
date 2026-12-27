import IntervalSums
import Sweep

/-! The first-period test for two runs, using the general periodic
criterion from Section 2 of the two-square paper. -/
namespace Strips
open Audit Audit.Greedy
variable {K : ℕ → Prop} {a t u n k : ℕ}

/-- K consists of two and a nonempty family in [u,t] with both
endpoints attained. In particular u=t is allowed. -/
structure Family (K : ℕ → Prop) (u t : ℕ) : Prop where
  two : K 2
  first : K u
  last : K t
  low : 5 ≤ u
  range : ∀ k, K k → k = 2 ∨ (u ≤ k ∧ k ≤ t)

/-- A maximum of at least five, and valid arities. -/
theorem Family.bounds (f : Family K u t) :
    5 ≤ u ∧ u ≤ t ∧ ∀ k, K k → 2 ≤ k ∧ k ≤ t := by
  have := f.low
  have := f.range u f.first
  refine ⟨f.low,by omega,?_⟩
  intro k v
  have := f.range k v
  omega

/-- Length of the first period, written using its last point. -/
def width (a t : ℕ) := t*(5*a-2)+1-a

/-- Ordinary translates of the two intervals, including translate zero. -/
def Copies (a t n : ℕ) := ∃ x j : ℕ, Base a x ∧ n = x+j*width a t

/-- Both expressions for the linear period and room for two runs. -/
theorem widthSpec (ha : 2 ≤ a) (ht : 5 ≤ t) :
    a+width a t = t*(5*a-2)+1 ∧ 10*a ≤ width a t ∧
    width a t = (5*t-1)*a-(2*t-1) := by
  have lo := Nat.mul_le_mul_right (5*a-2) ht
  have e : t*(5*a-2)+t*2 = t*5*a := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 2 ≤ 5*a), Nat.mul_assoc]
  have h : (5*t-1)*a+a = t*5*a := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega),Nat.mul_comm 5 t]
  unfold width
  omega

/-- The translate model is literally the periodic predicate used by
the general criterion. The base points are canonical residues. -/
theorem translates (ha : 2 ≤ a) (ht : 5 ≤ t) :
    Copies a t = Periodic a (width a t) (Base a) := by
  have := widthSpec ha ht
  funext x
  apply propext
  constructor
  · rintro ⟨y,j,b,rfl⟩
    have := limits ha b
    exact ⟨by omega,by rwa [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega : y < width a t)]⟩
  rintro ⟨_,v⟩
  exact ⟨_,x/width a t,v,by rw [Nat.mul_comm, Nat.mod_add_div]⟩

/-- Below the first repeat no summand can come from a translated copy. -/
theorem baseIff (ha : 2 ≤ a) (ht : 5 ≤ t) (nu : n < a+width a t) :
    Periodic a (width a t) (Base a) n ↔ Base a n := by
  rw [← translates ha ht]
  constructor
  · rintro ⟨x,j,v,rfl⟩
    have := (limits ha v).1
    cases j with
    | zero => simpa using v
    | succ j => rw [Nat.succ_mul] at nu; omega
  exact fun w => ⟨_,0,w,by simp⟩

/-- A base sum with any allowed length misses both runs and cannot
wrap into them. There is no hypothesis on adjacent lengths here. -/
theorem clean (f : Family K u t) (ha : 2 ≤ a) (hk : K k) :
    ¬ ModCollision (width a t) (Base a) k := by
  rintro ⟨x,h,v⟩
  have s : SumOf (Base a) k x := monoSum h (fun _ _ p => p.2)
  have z := sumBounds s (fun _ _ w => limits ha w)
  have w := f.bounds
  have h5 : 5 ≤ t := by omega
  have e := widthSpec ha h5
  have := Nat.mul_le_mul_right (5*a-2) (w.2.2 k hk).2
  have := Nat.mul_le_mul_right a (w.2.2 k hk).1
  have b := (baseIff ha h5 (by omega : x < a+width a t)).mp ⟨by omega,v⟩
  unfold Base at b
  rcases f.range k hk with rfl|r
  · have := (pairs ha).mp s
    omega
  have := Nat.mul_le_mul_right a (show 5 ≤ k by omega)
  omega

/-- The criterion reduced to a literal first-period equality. -/
theorem firstPeriod (f : Family K u t) (ha : 2 ≤ a) :
    W K a = Copies a t ↔
    ∀ n, a ≤ n → n ≤ t*(5*a-2) → ¬Base a n → Excluded K (Base a) n := by
  have := f.bounds
  have ht : 5 ≤ t := by omega
  have := widthSpec ha ht
  rw [translates ha ht,periodicCriterion (by omega : 1 ≤ a)
    (by omega : 0 < width a t) (fun k v => (f.bounds.2.2 k v).1),
    and_iff_right (fun _ => clean f ha)]
  constructor
  · intro cover x l r no
    have b : x < a+width a t := by omega
    obtain ⟨j,v,s⟩ := cover x l b (mt (baseIff ha ht b).mp no)
    exact ⟨j,v,monoSum s (fun _ _ h => (baseIff ha ht (by omega)).mp h)⟩
  intro c x l r no
  obtain ⟨j,v,s⟩ := c x l (by omega) (mt (baseIff ha ht r).mpr no)
  exact ⟨j,v,monoSum s (fun _ _ h => (baseIff ha ht (by omega)).mpr h)⟩

end Strips
