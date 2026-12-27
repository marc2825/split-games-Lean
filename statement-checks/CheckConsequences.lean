import StripThresholds
import Through16
import Five
import Thresholds

/-! Checks for the consequences of the classification, Sections 7 to 9. -/
namespace PaperEnd
open Squares
variable {K : ℕ → Prop} {a b t : ℕ}

/-- Corollary 7.1. Write the lower cutoff explicitly as max(2,ceil(t/4)).
The witnesses also have a genuine threshold on the lower side. -/
theorem c71 (f : Family K t) (x : max 2 ((t+3)/4) ≤ a) (y : max 2 ((t+3)/4) ≤ b) :
    (Member K a ↔ Member K b) ∧
    ∀ N : ℕ, ∃ u S, N < u ∧ Family S u ∧ 2 ≤ (u+3)/4-1 ∧
      ¬Member S ((u+3)/4-1) ∧ Member S ((u+3)/4) := by
  refine ⟨stableMembership f (by omega) (by omega) (by omega) (by omega),?_⟩
  intro N
  obtain ⟨u,S,h,v,r,s⟩ := sharpCutoff (N+12)
  exact ⟨u,S,by omega,v,by omega,r,s⟩

/-- Proposition 8.1. The collision statement allows t=9. The separate
structural criterion implies t at least ten whenever membership holds. -/
theorem p81 (f : Family K t) (ha : 2 ≤ a) :
    (∀ u j : ℕ, 9 ≤ u → 2 ≤ j → j ≤ u →
      (Collision 7 (-1) u a j ↔ j = 3 ∨ j = 9 ∨ j = u-1)) ∧
    ((Choice K 7 (-1) ∧ Member K a) ↔
      K 2 ∧ K 4 ∧ K 5 ∧ K 7 ∧ (K 6 ∨ K 8) ∧ ¬K 9 ∧ ¬K (t-1) ∧ Gaps K a) ∧
    (Choice K 7 (-1) → Member K a → 10 ≤ t ∧
      ∃ n, 2 ≤ n ∧ ∀ x, Member K x ↔ n ≤ x) := by
  refine ⟨?_,?_,?_⟩
  · intro u j hu hj le
    rw [thirdBranchCollision (by omega) (by omega) j (by omega) (by omega)]
    omega
  · rw [thirdIff f ha]
    constructor
    · rintro ⟨r,w⟩
      exact ⟨r.two,r.four,r.five,r.seven,r.extra,r.nine,r.last,w⟩
    rintro ⟨l,p,q,r,s,v,w,u⟩
    exact ⟨⟨f,l,p,q,r,s,v,w⟩,u⟩
  intro h v
  exact ⟨((thirdIff f ha).mp ⟨h,v⟩).1.ten,thirdRay f h ⟨a,v⟩⟩

/-- At every step, the natural-number conversion of the extremal recurrence
preserves its signed value. -/
theorem recurrence (ha : 2 ≤ a) :
    (peak a 0 : ℤ) = 28-ceiling 6 a ∧
    ∀ j, (peak a (j+1) : ℤ) = 4*(peak a j:ℤ)-6-ceiling ((peak a j:ℤ)-1) a := by
  constructor
  · have h := (firstPeak ha).1
    rw [peak] at h ⊢
    omega
  intro j
  have h := (peakStep ha j).2.1
  rw [peak] at h ⊢
  omega

/-- Corollary 8.3 uses n, not the zero-based sequence index. It includes
attainment and the four displayed values for a = 2. -/
theorem c83 (ha : 2 ≤ a) (n : ℕ) (hn : 6 ≤ n) :
    (∀ U u, Sized U n → Family U u → Choice U 7 (-1) → Member U a → u ≤ peak a (n-6)) ∧
    Sized (Star a (n-6)) n ∧ Family (Star a (n-6)) (peak a (n-6)) ∧
    Choice (Star a (n-6)) 7 (-1) ∧ Member (Star a (n-6)) a ∧
    peak 2 0 = 25 ∧ peak 2 1 = 82 ∧ peak 2 2 = 281 ∧ peak 2 3 = 978 := by
  have e := extremal ha (n-6)
  rw [show 6+(n-6) = n by omega] at e
  obtain ⟨l,b,f,c,m⟩ := e
  exact ⟨l,b,f,c,m,firstMaxima⟩

/-- Proposition 9.1. Test the rows of the table in their printed order.
Thresholds and maximum lengths have no upper bound. -/
theorem p91 (ht : 11 ≤ t) (a : ℕ) :
    Member (fun k => k = 2 ∨ k = 4 ∨ k = 5 ∨ k = 10 ∨ k = t) a ↔
    (2 ≤ a ∧ (t = 12 ∨ t = 14 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 20 ∨
      t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 26 ∨ t = 28 ∨ t = 29)) ∨
    (t = 30 ∧ 3 ≤ a) ∨ (t = 32 ∧ 5 ≤ a) ∨
    ((t = 13 ∨ t = 21 ∨ t = 27) ∧ a = 2) ∨
    (t = 19 ∧ 2 ≤ a ∧ a ≤ 3) ∨ (t = 25 ∧ 2 ≤ a ∧ a ≤ 4) ∨
    (t = 31 ∧ 3 ≤ a ∧ a ≤ 5) := fiveClassification ht a

open Squares.Small Squares.Small.Result

/-- The classes counted at their first failure have no earlier failure. -/
theorem failure (s : Flags) :
    (status s = fail2 ↔ ¬Member s.set 2) ∧
    (status s = fail3 ↔ Member s.set 2 ∧ ¬Member s.set 3) ∧
    (status s = fail4 ↔ Member s.set 2 ∧ Member s.set 3 ∧ ¬Member s.set 4) :=
  ⟨fiber s fail2,fiber s fail3,fiber s fail4⟩

/-- Proposition 9.2. Require the bijection, class meanings, explicit family,
and all counts in one statement. -/
theorem p92 :
    (∀ U : ℕ → Prop, (U 2 ∧ U 4 ∧ ¬U 3 ∧ ∀ k, U k → 2 ≤ k ∧ k ≤ 16) ↔
      ∃! s : Flags, s.set = U) ∧
    (∀ s r, status s = r ↔ Meaning s r) ∧
    (∀ s, status s = third ↔ Explicit s) ∧
    cube (fun _ => 1) = 4096 ∧
    count first + count second + count third = 307 ∧
    count first + count second = 115 ∧ count third = 192 ∧
    count fail2 + count fail3 + count fail4 = 3789 ∧
    count fail2 = 3681 ∧ count fail3 = 106 ∧ count fail4 = 2 := through16

/-- Proposition 9.3, with the period and the two runs expanded. -/
theorem p93 {u : ℕ} (f : Strips.Family K u t) (ha : 2 ≤ a) :
    (Audit.Greedy.W K a = fun n => ∃ x j : ℕ,
      ((a ≤ x ∧ x ≤ 2*a-1) ∨ (4*a-1 ≤ x ∧ x ≤ 5*a-2)) ∧
      n = x+j*((5*t-1)*a-(2*t-1))) ↔
    (u = 5 ∨ u = 6) ∧ ∀ i j, u ≤ i → Squares.Consecutive K i j → j*a ≤ i*(5*a-2)+1 := by
  have := f.bounds
  rw [← (Strips.widthSpec ha (show 5 ≤ t by omega)).2.2]
  exact Strips.criterion f ha

/-- Proposition 9.3, least eventual period and the two quantifiers on thresholds. -/
theorem p93periods {u : ℕ} (f : Strips.Family K u t) :
    (∀ b, 2 ≤ b → Audit.Greedy.W K b = Strips.Copies b t →
      ∀ d N, 0 < d → (∀ n, N ≤ n → (Audit.Greedy.W K b n ↔ Audit.Greedy.W K b (n+d))) →
        (5*t-1)*b-(2*t-1) ≤ d) ∧
    ((∀ b, 2 ≤ b → Audit.Greedy.W K b = Strips.Copies b t) ↔
      (u = 5 ∨ u = 6) ∧ ∀ i j, u ≤ i → Squares.Consecutive K i j → j ≤ 4*i) ∧
    ((∃ N : ℕ, ∀ b, N ≤ b → Audit.Greedy.W K b = Strips.Copies b t) ↔
      (u = 5 ∨ u = 6) ∧ ∀ i j, u ≤ i → Squares.Consecutive K i j → j ≤ 5*i-1) := by
  refine ⟨?_, Strips.allThresholds f, Strips.eventually f⟩
  intro b hb h d N hd hper
  have := f.bounds
  rw [← (Strips.widthSpec hb (show 5 ≤ t by omega)).2.2]
  exact (Strips.least f hb h).2.2 d N hd hper

end PaperEnd

#print axioms PaperEnd.c71
#print axioms PaperEnd.p81
#print axioms PaperEnd.recurrence
#print axioms PaperEnd.c83
#print axioms PaperEnd.p91
#print axioms PaperEnd.failure
#print axioms PaperEnd.p92
#print axioms PaperEnd.p93
#print axioms PaperEnd.p93periods
