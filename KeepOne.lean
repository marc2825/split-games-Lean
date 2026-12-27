import Greedy

/-! The deletion game in Section 4 of the heap paper. A move selects
one heap, deletes all the others, and replaces the survivor by all its
parts. In particular, these positions are not disjunctive sums. -/
namespace Audit.KeepOne
open Greedy
variable {K : ℕ → Prop} {m n k : ℕ} {xs ys : List ℕ}

/-- An ordered decomposition, as a list of actual heap sizes. -/
theorem listSum {P : ℕ → Prop} :
    SumOf P k n ↔ ∃ l : List ℕ, l.length = k ∧ l.sum = n ∧ ∀ x ∈ l, P x := by
  induction k generalizing n with
  | zero =>
    simp [SumOf,eq_comm]
  | succ k ih =>
    constructor
    · rintro ⟨x,y,rfl,h,s⟩
      obtain ⟨l,rfl,rfl,v⟩ := ih.mp s
      exact ⟨x::l,rfl,by simp,by simp only [List.mem_cons,forall_eq_or_imp]; exact ⟨h,v⟩⟩
    rintro ⟨l,e,rfl,h⟩
    cases l with
    | nil => simp at e
    | cons x l =>
      simp only [List.length_cons,Nat.succ.injEq] at e
      simp only [List.mem_cons,forall_eq_or_imp] at h
      exact ⟨x,l.sum,by simp,h.1,ih.mpr ⟨l,e,rfl,h.2⟩⟩

/-- Maximum heap size, with value zero at the empty position. -/
def height : List ℕ → ℕ
  | [] => 0
  | x::l => max x (height l)

/-- The selected heap is no larger than the current maximum. -/
theorem heightBound (h : n ∈ xs) : n ≤ height xs := by
  induction xs with
  | nil => simp at h
  | cons x l ih =>
    simp only [List.mem_cons] at h
    rw [height,le_max_iff]
    rcases h with rfl | v
    · exact .inl le_rfl
    · exact .inr (ih v)

/-- A legal move leaves exactly the parts of one selected heap. -/
def Move (K : ℕ → Prop) (m : ℕ) (xs ys : List ℕ) :=
  ys.sum ∈ xs ∧ K ys.length ∧ ∀ y ∈ ys, m ≤ y

/-- Deleting no other heaps is allowed. The split alone then gives
strict decrease of the maximum, even though the total stays fixed. -/
theorem smaller (hm : 1 ≤ m) (v : ∀ j, K j → 2 ≤ j) (r : Move K m xs ys) :
    height ys < height xs := by
  obtain ⟨h,b,u⟩ := r
  have len := v _ b
  have bound := heightBound h
  have size : ∀ l : List ℕ, (∀ x ∈ l, m ≤ x) →
      l.length ≤ l.sum ∧ height l + l.length ≤ l.sum + 1 := by
    intro l
    induction l with
    | nil => simp [height]
    | cons a l ih =>
      intro good
      have ha := good a (by simp)
      obtain ⟨b,c⟩ := ih fun x hx => good x (List.mem_cons_of_mem _ hx)
      rw [List.length_cons,List.sum_cons,height]
      omega
  have := size ys u
  omega

/-- Normal play. A winning move must leave a losing position. -/
def Wins (K : ℕ → Prop) (m : ℕ) (xs : List ℕ) : Prop :=
  ∃ ys, Move K m xs ys ∧ ∀ _ : height ys < height xs, ¬ Wins K m ys
termination_by height xs

/-- A legal position is losing exactly when all its heaps lie in the
greedy set. The empty position and a singleton are included. -/
theorem losing (hm : 1 ≤ m) (v : ∀ j, K j → 2 ≤ j) (xs : List ℕ)
    (legal : ∀ x ∈ xs, m ≤ x) :
    ¬ Wins K m xs ↔ ∀ x ∈ xs, W K m x := by
  have law := canonical hm v
  induction xs using (measure height).wf.induction with
  | h xs ih =>
    rw [Wins]
    constructor
    · intro no n hn
      refine (law n).mpr ⟨legal n hn,?_⟩
      rintro ⟨k,r,s⟩
      obtain ⟨ys,l,e,w⟩ := listSum.mp s
      have pos : ∀ y ∈ ys, m ≤ y := fun y hy => ((law y).mp (w y hy)).1
      have mv : Move K m xs ys := ⟨by rwa [e],by rwa [l],pos⟩
      exact no ⟨ys,mv,fun d => (ih ys d pos).mpr w⟩
    rintro all ⟨ys,mv,t⟩
    have d := smaller hm v mv
    have w := (ih ys d mv.2.2).mp (t d)
    exact ((law _).mp (all _ mv.1)).2 ⟨ys.length,mv.2.1,listSum.mpr ⟨ys,rfl,rfl,w⟩⟩

end Audit.KeepOne
