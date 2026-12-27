import Periodic

/-! Two-interval patterns. All inequalities here concern ordinary integer
sums before reducing modulo the proposed period. -/
namespace Strips
open Audit Audit.Greedy
variable {a k j n : ℕ}

/-- The two runs in one period. -/
def Base (a x : ℕ) := (a ≤ x ∧ x ≤ 2*a-1) ∨ (4*a-1 ≤ x ∧ x ≤ 5*a-2)

/-- Lower and upper bounds for a base point. -/
theorem limits (ha : 2 ≤ a) (v : Base a n) : a ≤ n ∧ n ≤ 5*a-2 := by
  unfold Base at v
  omega

/-- Move a chosen number of summands from the first interval to the second. -/
theorem translate (ha : 2 ≤ a) (hj : j ≤ k)
    (h : SumOf (fun x => a ≤ x ∧ x ≤ 2*a-1) k n) :
    SumOf (Base a) k (n+j*(3*a-1)) := by
  induction k generalizing n j with
  | zero =>
    have : j = 0 := by omega
    simpa [this,SumOf] using h
  | succ k ih =>
    obtain ⟨x,y,rfl,hx,hy⟩ := h
    cases j with
    | zero =>
      exact ⟨x,_,by simp,Or.inl hx,ih (j:=0) (by omega) hy⟩
    | succ j =>
      exact ⟨x+(3*a-1),_,by rw [Nat.succ_mul]; omega,
        Or.inr (by omega),ih (j:=j) (by omega) hy⟩

/-- The interval obtained using j translated summands is filled in full. -/
theorem fill (ha : 2 ≤ a) (hj : j ≤ k) (l : k*a+j*(3*a-1) ≤ n)
    (r : n ≤ k*(2*a-1)+j*(3*a-1)) : SumOf (Base a) k n := by
  have h := interval (l:=a) (u:=2*a-1) (P:=fun i => a ≤ i ∧ i ≤ 2*a-1)
    (fun _ p q => ⟨p,q⟩) k (n-j*(3*a-1)) (by omega) (by omega)
  have e := translate ha hj h
  rwa [Nat.sub_add_cancel (by omega : j*(3*a-1) ≤ n)] at e

/-- Exact two-term sumset. The gap between the last two intervals is real. -/
theorem pairs (ha : 2 ≤ a) :
    SumOf (Base a) 2 n ↔ (2*a ≤ n ∧ n ≤ 4*a-2) ∨
      (5*a-1 ≤ n ∧ n ≤ 7*a-3) ∨ (8*a-2 ≤ n ∧ n ≤ 10*a-4) := by
  constructor
  · rintro ⟨x,y,rfl,hx,z,t,rfl,hz,h⟩
    change t = 0 at h
    unfold Base at hx hz
    omega
  rintro (w|w|w)
  · exact fill ha (by decide : 0 ≤ 2) (by omega) (by omega)
  · exact fill ha (by decide : 1 ≤ 2) (by omega) (by omega)
  · exact fill ha (by decide : 2 ≤ 2) (by omega) (by omega)

/-- From five terms onward all translated intervals meet or are adjacent.
The proof picks the first interval whose right endpoint reaches n. -/
theorem many (ha : 2 ≤ a) (hk : 5 ≤ k) :
    SumOf (Base a) k n ↔ k*a ≤ n ∧ n ≤ k*(5*a-2) := by
  constructor
  · exact fun w => sumBounds w (fun _ _ u => limits ha u)
  rintro ⟨lo,hi⟩
  have e : k*(5*a-2) = k*(2*a-1)+k*(3*a-1) := by
    rw [← Nat.mul_add,show 2*a-1+(3*a-1) = 5*a-2 by omega]
  have ex : ∃ j, n ≤ k*(2*a-1)+j*(3*a-1) := ⟨k,by omega⟩
  refine fill ha (show Nat.find ex ≤ k from Nat.find_min' ex (by omega)) ?_ (Nat.find_spec ex)
  by_cases z : Nat.find ex = 0
  · simpa [z] using lo
  have u := Nat.find_min ex (show Nat.find ex-1 < Nat.find ex by omega)
  have s : Nat.find ex*(3*a-1) = (Nat.find ex-1)*(3*a-1)+(3*a-1) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  have b : k*(2*a-1) = k*a+k*(a-1) := by
    rw [← Nat.mul_add,show a+(a-1) = 2*a-1 by omega]
  have := Nat.mul_le_mul_right (a-1) hk
  omega
end Strips
