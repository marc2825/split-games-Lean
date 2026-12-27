import Rays

/-! Index the 4,096 sets of Proposition 9.2 by twelve independent bits. -/
namespace Squares.Small

/-- The inclusion bits of the optional lengths, in increasing order. -/
structure Flags where
  b5 : Bool
  b6 : Bool
  b7 : Bool
  b8 : Bool
  b9 : Bool
  b10 : Bool
  b11 : Bool
  b12 : Bool
  b13 : Bool
  b14 : Bool
  b15 : Bool
  b16 : Bool

/-- Lengths 2 and 4 are compulsory. All other lengths outside 5..16 are absent. -/
def Flags.get (s : Flags) : ℕ → Bool
  | 2 | 4 => true
  | 5 => s.b5
  | 6 => s.b6
  | 7 => s.b7
  | 8 => s.b8
  | 9 => s.b9
  | 10 => s.b10
  | 11 => s.b11
  | 12 => s.b12
  | 13 => s.b13
  | 14 => s.b14
  | 15 => s.b15
  | 16 => s.b16
  | _ => false

def Flags.set (s : Flags) (k : ℕ) := s.get k = true

def Universe (K : ℕ → Prop) := K 2 ∧ K 4 ∧ ¬ K 3 ∧ ∀ k, K k → 2 ≤ k ∧ k ≤ 16

/-- Membership beyond 16 is impossible. -/
theorem outside (s : Flags) (k : ℕ) (l : 16 < k) : ¬ s.set k := by
  have eq : k = (k-17)+17 := by omega
  rw [eq]; exact Bool.false_ne_true

/-- Every assignment lies in the prescribed universe. -/
theorem included (s : Flags) : Universe s.set := by
  refine ⟨rfl,rfl,Bool.false_ne_true,?_⟩
  intro k h
  by_cases hi : 16 < k
  · exact (outside s k hi h).elim
  have n0 : k ≠ 0 := by rintro rfl; exact Bool.false_ne_true h
  have n1 : k ≠ 1 := by rintro rfl; exact Bool.false_ne_true h
  omega

/-- No two assignments give the same length set. -/
theorem uniqueFlags {s u : Flags} (eq : s.set = u.set) : s = u := by
  have b (n : ℕ) : s.get n = u.get n := by
    have h : s.get n = true ↔ u.get n = true := Iff.of_eq (congrFun eq n)
    cases a : s.get n <;> cases c : u.get n <;> simp_all
  cases s; cases u
  rw [Flags.mk.injEq]
  exact ⟨b 5,b 6,b 7,b 8,b 9,b 10,b 11,b 12,b 13,b 14,b 15,b 16⟩

/-- Each admissible input has exactly one representation in the Boolean cube. -/
theorem enumerate {K : ℕ → Prop} (h : Universe K) : ∃! s : Flags, s.set = K := by
  classical
  let s : Flags := ⟨decide (K 5),decide (K 6),decide (K 7),decide (K 8),decide (K 9),decide (K 10),decide (K 11),decide (K 12),decide (K 13),decide (K 14),decide (K 15),decide (K 16)⟩
  have eq : s.set = K := by
    funext k
    apply propext
    by_cases l : 16 < k
    · exact iff_of_false (outside s k l) (fun v => by have := h.2.2.2 k v; omega)
    have n0 : ¬ K 0 := fun v => by have := h.2.2.2 0 v; omega
    have n1 : ¬ K 1 := fun v => by have := h.2.2.2 1 v; omega
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Flags.set,Flags.get,s,n0,n1,h.1,h.2.1,h.2.2.1]
  exact ⟨s,eq,fun u e => uniqueFlags (e.trans eq.symm)⟩

/-- Largest selected index up to n, returning zero on an empty prefix. -/
def Flags.high (s : Flags) : ℕ → ℕ
  | 0 => 0
  | n+1 => if s.get (n+1) then n+1 else s.high n

def Flags.top (s : Flags) := s.high 16

/-- Maximum and upper bound for a nonempty prefix. -/
theorem highSpec (s : Flags) (n : ℕ) :
    (s.high n = 0 ∨ s.set (s.high n)) ∧ s.high n ≤ n ∧ ∀ k, k ≤ n → s.set k → k ≤ s.high n := by
  induction n with
  | zero => rw [Flags.high]; exact ⟨.inl rfl,le_rfl,fun _ h _ => h⟩
  | succ n ih =>
    rw [Flags.high]; split
    · rename_i h; exact ⟨.inr h,le_rfl,fun _ l _ => l⟩
    · rename_i h
      refine ⟨ih.1,by have := ih.2.1; omega,?_⟩
      intro k l v
      by_cases e : k = n+1
      · subst k; exact (h v).elim
      exact ih.2.2 k (by omega) v

/-- The selected maximum satisfies the hypotheses of Theorem 1.1(b). -/
theorem family (s : Flags) : Family s.set s.top := by
  have h := included s
  obtain ⟨v,_,u⟩ := highSpec s 16
  have := u 4 (by decide) h.2.1
  exact ⟨fun k w => (h.2.2.2 k w).1,h.2.2.1,v.resolve_left (by omega),
    fun k w => u k (h.2.2.2 k w).2 w⟩

end Squares.Small
