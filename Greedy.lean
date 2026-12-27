import Mover

/-! The ordinary greedy K-sum-free set in stone coordinates.
    This is shared by G, Corollary 3.2 and S, Lemma 2.3. -/
namespace Audit.Greedy
variable {K : ℕ → Prop} {k a n m : ℕ} {U V : ℕ → Prop}

/-- A forbidden sum with an allowed number of terms, repetitions permitted. -/
def Excluded (K U : ℕ → Prop) (n : ℕ) := ∃ k, K k ∧ SumOf U k n

/-- The greedy recursion, including the threshold. -/
def Law (K : ℕ → Prop) (a : ℕ) (U : ℕ → Prop) :=
  ∀ n, U n ↔ a ≤ n ∧ ¬Excluded K U n

/-- In a sum of at least two positive terms every term is below the sum. -/
theorem strictSum (hk : 2 ≤ k) (pos : ∀ i, U i → 0 < i)
    (w : SumOf U k n) (f : ∀ i, i < n → U i → V i) : SumOf V k n := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨i,j,rfl,u,z⟩ := w
    have a := pos i u
    have d := sumBounds (l:=1) (u:=j) z (fun y l e => ⟨pos y e,l⟩)
    rw [Nat.mul_one] at d
    exact ⟨i,j,rfl,f i (by omega) u,monoSum z fun y l => f y (by omega)⟩

/-- Accepted integers, defined by a well-founded recursion on the total. -/
def W (K : ℕ → Prop) (a n : ℕ) : Prop :=
  a ≤ n ∧ ¬Excluded K (fun i => if _h : i < n then W K a i else False) n
termination_by n

/-- The well-founded definition satisfies the unrestricted greedy equation. -/
theorem canonical (ha : 1 ≤ a) (valid : ∀ k, K k → 2 ≤ k) :
    Law K a (W K a) := by
  intro n
  have pos : ∀ i, W K a i → 0 < i := by
    intro i hi; rw [W] at hi; omega
  conv => lhs; rw [W]
  constructor
  · rintro ⟨lo,no⟩
    refine ⟨lo,?_⟩
    rintro ⟨k,ok,si⟩
    exact no ⟨k,ok,strictSum (valid _ ok) pos si (fun i hi u => by simpa [hi] using u)⟩
  · rintro ⟨lo,no⟩
    refine ⟨lo,?_⟩
    rintro ⟨k,ok,si⟩
    exact no ⟨k,ok,monoSum si (fun i _ u => by split at u <;> simp_all)⟩

/-- The unrestricted greedy equation determines a unique set. -/
theorem unique (ha : 1 ≤ a) (valid : ∀ k, K k → 2 ≤ k) (u : Law K a U) :
    W K a = U := by
  have w := canonical ha valid
  funext n
  apply propext
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have eq : Excluded K (W K a) n ↔ Excluded K U n := by
      constructor
      · rintro ⟨k,ok,si⟩
        exact ⟨k,ok,strictSum (valid _ ok) (fun i v => Nat.le_trans ha ((w i).mp v).1)
          si (fun i l => (ih i l).mp)⟩
      · rintro ⟨k,ok,si⟩
        exact ⟨k,ok,strictSum (valid _ ok) (fun i v => Nat.le_trans ha ((u i).mp v).1)
          si (fun i l => (ih i l).mpr)⟩
    exact (w n).trans ((and_congr_right fun _ => not_congr eq).trans (u n).symm)

/-- Translate a set of slacks into stone coordinates. -/
def Shift (m : ℕ) (U : ℕ → Prop) (x : ℕ) := ∃ y, U y ∧ x = y+m

/-- Translating every term by m shifts a k-fold sum by km. -/
theorem shiftIff :
    SumOf (Shift m U) k n ↔ ∃ y, SumOf U k y ∧ n = y+k*m := by
  induction k generalizing n with
  | zero => simp [SumOf]
  | succ k ih =>
    constructor
    · rintro ⟨i,j,rfl,⟨x,u,rfl⟩,w⟩
      obtain ⟨y,t,rfl⟩ := ih.mp w
      exact ⟨_,⟨x,y,rfl,u,t⟩,by rw [Nat.succ_mul]; omega⟩
    · rintro ⟨_,⟨i,j,rfl,u,t⟩,rfl⟩
      exact ⟨i+m,j+k*m,by rw [Nat.succ_mul]; omega,⟨i,u,rfl⟩,ih.mpr ⟨j,t,rfl⟩⟩

end Audit.Greedy
