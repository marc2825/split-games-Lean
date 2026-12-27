import Gaps

/-! Recover the admissible triple from the first accepted row, S Proposition 3.1. -/
namespace Squares
open Audit Audit.Greedy

def Initial (a n : ℕ) := a ≤ n ∧ n ≤ 2*a-1
def Block (a p n : ℕ) := Initial a n ∨ n = p
def RowZero (a p r d n : ℕ) := Block a p n ∨ n = r ∨
  (a+d ≤ n ∧ n ≤ 2*a-1+d) ∨ n = r+d

/-- N(U), with the last element of U supplied explicitly. -/
noncomputable def nextPoint (K U : ℕ → Prop) (last : ℕ) : ℕ := by
  classical
  exact if h : ∃ n, last < n ∧ ¬ Excluded K U n then Nat.find h else 0

variable {K U : ℕ → Prop} {a t b q : ℕ}

/-- A finite upper bound for the search for N(U), even if U is not
    an initial segment of the greedy set. -/
theorem nextBound (cap : ∀ k, K k → k ≤ t) (ub : ∀ n, U n → n ≤ b) :
    b < nextPoint K U b ∧ ¬ Excluded K U (nextPoint K U b) ∧ nextPoint K U b ≤ (t+1)*b+1 := by
  classical
  have w : b < (t+1)*b+1 ∧ ¬ Excluded K U ((t+1)*b+1) := by
    rw [Nat.succ_mul]
    refine ⟨by omega,?_⟩
    rintro ⟨k,v,s⟩
    have := sumBounds (l:=0) (u:=b) s (fun n _ z => ⟨Nat.zero_le _,ub n z⟩)
    have := Nat.mul_le_mul_right b (cap _ v)
    omega
  have ex : ∃ n, b < n ∧ ¬ Excluded K U n := ⟨_,w⟩
  unfold nextPoint; rw [dif_pos ex]
  exact ⟨(Nat.find_spec ex).1,(Nat.find_spec ex).2,Nat.find_min' ex w⟩

/-- The greedy rule determines the next point from a known prefix. -/
theorem advance {V : ℕ → Prop} (law : Law K a V) (valid : ∀ k, K k → 2 ≤ k)
    (ha : 1 ≤ a) (ab : a ≤ b) (lt : b < q) (ok : V q)
    (pre : ∀ n, n < q → (V n ↔ U n)) (ub : ∀ n, U n → n ≤ b) :
    nextPoint K U b = q := by
  classical
  have w : b < q ∧ ¬Excluded K U q := by
    refine ⟨lt,?_⟩
    rintro ⟨k,v,s⟩
    exact ((law q).mp ok).2 ⟨k,v,monoSum s fun i _ u =>
      (pre i (by have := ub i u; omega)).mpr u⟩
  have ex : ∃ n, b < n ∧ ¬ Excluded K U n := ⟨_,w⟩
  unfold nextPoint; rw [dif_pos ex]
  refine Nat.le_antisymm (Nat.find_min' ex w) ?_
  by_contra h
  have less : Nat.find ex < q := by omega
  obtain ⟨lo,no⟩ := Nat.find_spec ex
  have point : V (Nat.find ex) := by
    apply (law _).mpr
    refine ⟨by omega,?_⟩
    rintro ⟨k,v,s⟩
    exact no ⟨k,v,strictSum (valid _ v) (fun i z => Nat.le_trans ha ((law i).mp z).1)
      s fun i l => (pre i (by omega)).mp⟩
  have := ub _ ((pre _ less).mp point)
  omega

namespace Grid
variable (g : Grid)

def p := g.a+(g.d-g.h)
def spot := g.a+g.h+(g.a-1)

/-- First-row endpoints, including the two holes adjacent to p. -/
theorem ordered : 2 ≤ g.a ∧ 2*g.a < g.p ∧ g.p+1 < g.spot ∧
    g.spot < g.a+g.d ∧ 2*g.a-1+g.d < g.spot+g.d ∧ g.spot+g.d < g.a+g.m := by
  have := g.bounds
  have := g.ha
  unfold spot p L C at *
  omega

/-- Below the next row the accepted set is precisely V₀. -/
theorem firstRow {n : ℕ} (l : n < g.a+g.m) :
    g.Accept n ↔ RowZero g.a g.p g.spot g.d n := by
  have h := g.ordered
  by_cases lo : g.a ≤ n
  · have bd := g.bounds
    have mp := (g.origin (i:=1) (by omega) (by omega)).2.1
    rw [one_mul] at mp
    rw [g.rowIff (i:=0) (e:=(n:ℤ)-g.a) (by rw [zero_mul]; omega)
      le_rfl (by omega) (by omega) (by omega) (by omega)]
    unfold Row RowZero Block Initial
    unfold L C spot p at *
    omega
  have no : ¬g.Accept n := fun x => lo x.1
  rw [iff_false_left no]
  unfold RowZero Block Initial
  omega

/-- Three successive searches in the first row fix p, the next isolated
    point and the origin of row one. The length 2 is compulsory. -/
theorem recovery (valid : ∀ k, K k → 2 ≤ k) (law : Law K g.a g.Accept) :
    K 2 ∧ nextPoint K (Initial g.a) (2*g.a-1) = g.p ∧
    nextPoint K (Block g.a g.p) g.p = g.spot ∧
    nextPoint K (RowZero g.a g.p g.spot g.d) (g.spot+g.d) = g.a+g.m := by
  have h := g.ordered
  have data (n : ℕ) (l : n < g.a+g.m) := g.firstRow l
  unfold RowZero Block Initial at data
  refine ⟨?_,?_,?_,?_⟩
  · have no : ¬g.Accept (2*g.a) := by rw [data _ (by omega)]; omega
    have miss : Excluded K g.Accept (2*g.a) := by
      by_contra u; exact no ((law _).mpr ⟨by omega,u⟩)
    obtain ⟨k,v,s⟩ := miss
    have z := sumBounds (l:=g.a) (u:=2*g.a) s (fun _ l x => ⟨x.1,l⟩)
    have := le_of_mul_le_mul_right z.1 (by omega : 0 < g.a)
    rwa [show (2:ℕ) = k by have := valid _ v; omega]
  · apply advance law valid (by omega) (by omega) (by omega)
    · rw [data _ (by omega)]; omega
    · intro n l; rw [data _ (by omega)]; unfold Initial; omega
    · intro n w; exact w.2
  · apply advance law valid (by omega) (by omega) (by omega)
    · rw [data _ (by omega)]; omega
    · intro n l; rw [data _ (by omega)]; unfold Block Initial; omega
    · intro n w; unfold Block Initial at w; omega
  · apply advance law valid (by omega) (by omega) (by omega)
    · have := (g.origin (i:=1) (by omega) (by have := g.bounds; omega)).2.2
      rw [one_mul] at this
      exact (g.hitNat (by omega) (by rw [Int.natCast_add])).mp this
    · exact fun _ l => g.firstRow l
    · intro n w; unfold RowZero Block Initial at w; omega

end Grid
end Squares
