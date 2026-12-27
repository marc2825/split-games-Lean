import PartB

/-! The five-length family in Proposition 9.1. -/
namespace Squares

def Five (t k : ℕ) := k = 2 ∨ k = 4 ∨ k = 5 ∨ k = 10 ∨ k = t

variable {a t : ℕ}

/-- Structural and gap tests for the family, with the only variable
    collision test left in its arithmetic form. -/
theorem fiveTests (ha : 2 ≤ a) (ht : 11 ≤ t) :
    Member (Five t) a ↔ 12 ≤ t ∧ 9 ≤ (34-(t:ℤ))*a ∧ ¬ Test 6 0 t a := by
  have f : Family (Five t) t := by
    refine ⟨?_,?_,?_,?_⟩ <;> unfold Five <;> intros <;> omega
  have p : Choice (Five t) 6 0 := .inl ⟨rfl,rfl,by unfold Five; omega⟩
  have ten : Five t 10 := by unfold Five; omega
  have e : edge (Five t) a 10 = G 10 a := by
    unfold edge; rw [if_neg (show ¬Five t (10-1) by unfold Five; omega)]; rfl
  have u : (t:ℤ)*a ≤ edge (Five t) a 10 ↔ 9 ≤ (34-(t:ℤ))*a := by
    rw [e]; unfold G; constructor <;> intro z <;> linarith only [z]
  rw [classification f p ha,checksIff]
  constructor
  · rintro ⟨r,c,w⟩
    have h := r.last
    have con : Consecutive (Five t) 10 t := by
      refine ⟨ten,f.top,by omega,?_⟩; unfold Five; intros; omega
    exact ⟨by unfold Five at h; omega,u.mp (w _ _ con (by decide)),c t f.top⟩
  · rintro ⟨l,y,z⟩
    refine ⟨⟨f,?_,?_,?_,by omega,?_,p⟩,?_,?_⟩
    · unfold Five; omega
    · unfold Five; omega
    · unfold Five; omega
    · unfold Five; omega
    · rintro k (rfl|rfl|rfl|rfl|rfl)
      all_goals first | exact z | (norm_num [Test,B,W,Z] <;> omega)
    rintro i j ⟨v,w,b,c⟩ hi
    have h : ¬ (i < 10 ∧ 10 < j) := fun d => c 10 d.1 d.2 ten
    unfold Five at v w
    rcases (show (i = 5 ∧ j = 10) ∨ (i = 10 ∧ j = t) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · apply le_trans _ (edgeLimits _ _ (by omega) _).1
      unfold G; norm_num; omega
    · exact u.mpr y

/-- The complete threshold table, with every omitted length giving the empty set. -/
def FiveTable (t a : ℕ) :=
  (2 ≤ a ∧ (t = 12 ∨ t = 14 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 20 ∨
    t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 26 ∨ t = 28 ∨ t = 29)) ∨
  (t = 30 ∧ 3 ≤ a) ∨ (t = 32 ∧ 5 ≤ a) ∨
  ((t = 13 ∨ t = 21 ∨ t = 27) ∧ a = 2) ∨
  (t = 19 ∧ 2 ≤ a ∧ a ≤ 3) ∨ (t = 25 ∧ 2 ≤ a ∧ a ≤ 4) ∨
  (t = 31 ∧ 3 ≤ a ∧ a ≤ 5)

set_option maxHeartbeats 1000000
/-- Proposition 9.1. All t ≥ 11 and every natural threshold. -/
theorem fiveClassification (ht : 11 ≤ t) (a : ℕ) :
    Member (Five t) a ↔ FiveTable t a := by
  by_cases ha : 2 ≤ a
  · rw [fiveTests ha ht]
    by_cases big : 34 ≤ t
    · have h := mul_nonpos_of_nonpos_of_nonneg (show 34-(t:ℤ) ≤ 0 by omega)
        (Int.natCast_nonneg a)
      unfold FiveTable; omega
    rcases (show t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 25 ∨ t = 26 ∨ t = 27 ∨ t = 28 ∨ t = 29 ∨ t = 30 ∨ t = 31 ∨ t = 32 ∨ t = 33 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [Test,B,W,Z,FiveTable] <;> omega
  have no : ¬ Member (Five t) a := by
    rintro ⟨g,rfl,_⟩; exact ha g.ha
  rw [iff_false_left no]; unfold FiveTable; omega

end Squares
