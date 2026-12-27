import Rank

/-! A family attaining the upper bound from Rank. -/
namespace Squares

/-- The proposed maximizing set K* of size 6+n. -/
def Star (a n k : ℕ) :=
  k = 2 ∨ k = 4 ∨ k = 5 ∨ k = 7 ∨ k = 8 ∨ ∃ j, j ≤ n ∧ k = peak a j

variable {a n i j : ℕ}

/-- The increasing enumeration starts with 2,4,5,7,8 and then uses the recurrence. -/
theorem starSize (ha : 2 ≤ a) (n : ℕ) : Sized (Star a n) (6+n) := by
  let f (r : ℕ) := if r < 5 then (if r = 0 then 2 else if r ≤ 2 then r+3 else r+4)
    else peak a (r-5)
  refine ⟨f,?_,?_⟩
  · intro i j l u
    have h := (peakStep ha (j-5)).1
    by_cases b : j < 5
    · unfold f; rw [if_pos b,if_pos (by omega : i < 5)]
      repeat' first | omega | split
    by_cases c : i < 5
    · unfold f; rw [if_neg b,if_pos c]; split <;> first | omega | split <;> omega
    unfold f; rw [if_neg b,if_neg c]
    have := peakSep ha (by omega : i-5 < j-5); omega
  intro k
  constructor
  · rintro (rfl|rfl|rfl|rfl|rfl|⟨j,l,rfl⟩)
    · exact ⟨0,by omega,rfl⟩
    · exact ⟨1,by omega,rfl⟩
    · exact ⟨2,by omega,rfl⟩
    · exact ⟨3,by omega,rfl⟩
    · exact ⟨4,by omega,rfl⟩
    exact ⟨j+5,by omega,by unfold f; rw [if_neg (by omega : ¬ j+5 < 5),Nat.add_sub_cancel]⟩
  · rintro ⟨r,l,rfl⟩
    unfold f
    split
    · rename_i h
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with
        rfl|rfl|rfl|rfl|rfl <;> norm_num [Star]
    · exact .inr (.inr (.inr (.inr (.inr ⟨r-5,by omega,rfl⟩))))

/-- No peak has a predecessor in the set. -/
theorem starPred (ha : 2 ≤ a) (n j : ℕ) : ¬Star a n (peak a j-1) := by
  have := (peakStep ha j).1
  rintro (e|e|e|e|e|⟨i,_,e⟩)
  all_goals first | omega | skip
  rcases lt_trichotomy i j with h|rfl|h
  · have := peakSep ha h; omega
  · omega
  · have := peakSep ha h; omega

/-- The candidate is a third-branch length set with the right maximum. -/
theorem starStructure (ha : 2 ≤ a) (n : ℕ) : Third (Star a n) (peak a n) := by
  have h := (peakStep ha n).1
  have aux (x : ℕ) (v : Star a n x) : (x = 2 ∨ x = 4 ∨ x = 5 ∨ x = 7 ∨ x = 8 ∨ 25 ≤ x) ∧
      x ≤ peak a n := by
    rcases v with e|e|e|e|e|⟨j,l,rfl⟩
    all_goals first | omega | skip
    have := (peakStep ha j).1
    by_cases e : j = n
    · subst j; omega
    have := peakSep ha (by omega : j < n); omega
  refine ⟨⟨fun k v => by have := aux k v; omega,fun v => by have := aux 3 v; omega,?_,
    fun k v => (aux k v).2⟩,?_,?_,?_,?_,.inr ?_,fun v => by have := aux 9 v; omega,starPred ha n n⟩
  · exact .inr (.inr (.inr (.inr (.inr ⟨n,le_rfl,rfl⟩))))
  all_goals norm_num [Star]

/-- The maximizing family meets every adjacent length test. -/
theorem starGaps (ha : 2 ≤ a) (n : ℕ) : Gaps (Star a n) a := by
  have f := starStructure ha n
  rintro i j ⟨v,w,l,c⟩ b
  have atMost (k : ℕ) (h : i < k) (u : Star a n k) : j ≤ k := by
    by_contra g; exact c k h (by omega) u
  rcases v with e|e|rfl|rfl|rfl|⟨s,r,rfl⟩
  · omega
  · omega
  · exact shortGap ha b (atMost 7 (by decide) f.seven)
  · have := atMost 8 (by decide) (by norm_num [Star]); apply shortGap ha b; omega
  · have z := firstPeak ha
    have u := atMost (peak a 0) (by omega)
      (.inr (.inr (.inr (.inr (.inr ⟨0,by omega,rfl⟩)))))
    unfold edge
    rw [if_pos (show Star a n (8-1) from f.seven)]
    exact (z.2 _).mp (Int.ofNat_le.mpr u)
  · have sn : s < n := by
      have := f.cap j w
      by_contra h; rw [show s = n by omega] at l; omega
    have z := peakStep ha s
    have u := atMost (peak a (s+1)) (by omega)
      (.inr (.inr (.inr (.inr (.inr ⟨s+1,by omega,rfl⟩)))))
    unfold edge
    rw [if_neg (starPred ha n s)]
    exact (z.2.2 _).mp (Int.ofNat_le.mpr u)

/-- Corollary 8.3. The maximum for n+6 lengths is attained by K*.
    The first conjunct ranges over all length sets of this cardinality. -/
theorem extremal (ha : 2 ≤ a) (n : ℕ) :
    (∀ K t, Sized K (6+n) → Family K t → Choice K 7 (-1) → Member K a → t ≤ peak a n) ∧
    Sized (Star a n) (6+n) ∧ Family (Star a n) (peak a n) ∧
    Choice (Star a n) 7 (-1) ∧ Member (Star a n) a := by
  have h := starStructure ha n
  exact ⟨fun _ _ => thirdBound ha,starSize ha n,h.toFamily,
    (thirdIff h.toFamily ha).mpr ⟨h,starGaps ha n⟩⟩

end Squares
