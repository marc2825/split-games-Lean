import SmallTests
import Histogram

/-! Correctness of the partition and counts in Proposition 9.2. -/
namespace Squares.Small
open Result

def All (s : Flags) := ∀ a, 2 ≤ a → Member s.set a

/-- What each of the six outcomes says about the actual greedy sets. -/
def Meaning (s : Flags) : Result → Prop
  | fail2 => ¬ Member s.set 2
  | fail3 => Member s.set 2 ∧ ¬ Member s.set 3
  | fail4 => Member s.set 2 ∧ Member s.set 3 ∧ ¬ Member s.set 4
  | first => Choice s.set 6 0 ∧ All s
  | second => Choice s.set 6 1 ∧ All s
  | third => Choice s.set 7 (-1) ∧ All s

variable {s : Flags} {m d : ℤ}

/-- For this universe stabilization makes the three tests exhaustive. -/
theorem allIff (s : Flags) : All s ↔ Member s.set 2 ∧ Member s.set 3 ∧ Member s.set 4 := by
  constructor
  · exact fun h => ⟨h 2 le_rfl,h 3 (by decide),h 4 (by decide)⟩
  rintro ⟨x,y,z⟩ a ha
  have := ((included s).2.2.2 _ (family s).top).2
  rcases (show a = 2 ∨ a = 3 ∨ 4 ≤ a by omega) with rfl|rfl|l
  · exact x
  · exact y
  exact (stableMembership (family s) (by decide : 2 ≤ 4) ha (by omega) (by omega)).mp z

/-- Once the structural and gap tests at 2 pass, only the collision
    inequalities remain at all larger thresholds. -/
theorem bitTest (p : Choice s.set m d) (h : s.core = true) {a : ℕ} (ha : 2 ≤ a) :
    Member s.set a ↔ Clear s.set m d a :=
  ⟨fun v => ((coreAndClear p ha).mpr ⟨h,v⟩).2,fun v => ((coreAndClear p ha).mp ⟨h,v⟩).2⟩

/-- The decision tree is sound for each of the 4,096 inputs. -/
theorem sound (s : Flags) : Meaning s (status s) := by
  unfold status
  split
  · rename_i h
    split
    · rename_i seven
      split
      · rename_i extra
        have p : Choice s.set 7 (-1) :=
          .inr (.inr ⟨rfl,rfl,seven,(by simpa only [Bool.or_eq_true] using extra : s.b6 = true ∨ s.b8 = true)⟩)
        have eq (n : ℕ) (hn : 2 ≤ n) : Member s.set n ↔ s.b9 ≠ true :=
          (bitTest p h hn).trans (clearThird s hn)
        split
        · rename_i bad; exact fun v => ((eq _ le_rfl).mp v) bad
        · rename_i ok; exact ⟨p,fun n hn => (eq n hn).mpr ok⟩
      · rename_i extra
        simp only [Bool.or_eq_true,not_or] at extra
        have p : Choice s.set 6 1 := .inr (.inl ⟨rfl,rfl,seven,extra.1,extra.2⟩)
        have two := (bitTest p h (by decide : 2 ≤ 2)).trans (clear612 s)
        have three := (bitTest p h (by decide : 2 ≤ 3)).trans (clear613 s)
        have four := (bitTest p h (by decide : 2 ≤ 4)).trans (clear614 s)
        split
        · rename_i bad
          simp only [Bool.or_eq_true] at bad
          intro v
          obtain ⟨_,_,u,w,z⟩ := two.mp v
          exact bad.elim (fun a => a.elim u w) z
        rename_i t
        simp only [Bool.or_eq_true,not_or] at t
        have pass := two.mpr ⟨extra.1,extra.2,t.1.1,t.1.2,t.2⟩
        split
        · rename_i bad
          simp only [Bool.or_eq_true] at bad
          refine ⟨pass,fun v => ?_⟩
          obtain ⟨_,_,u,_,w,_,_,z⟩ := three.mp v
          exact bad.elim (fun a => a.elim u w) z
        rename_i u
        simp only [Bool.or_eq_true,not_or] at u
        have pass3 := three.mpr ⟨extra.1,extra.2,u.1.1,t.1.1,u.1.2,t.1.2,t.2,u.2⟩
        split
        · rename_i bad
          refine ⟨pass,pass3,fun v => ?_⟩
          obtain ⟨_,_,_,_,_,_,no,_⟩ := four.mp v
          exact no bad
        rename_i good
        exact ⟨p,(allIff s).mpr ⟨pass,pass3,four.mpr
          ⟨extra.1,extra.2,u.1.1,t.1.1,u.1.2,t.1.2,good,t.2,u.2⟩⟩⟩
    · rename_i no
      have p : Choice s.set 6 0 := .inl ⟨rfl,rfl,no⟩
      have two := (bitTest p h (by decide : 2 ≤ 2)).trans (clear602 s)
      have three := (bitTest p h (by decide : 2 ≤ 3)).trans (clear603 s)
      have four := (bitTest p h (by decide : 2 ≤ 4)).trans (clear604 s)
      split
      · rename_i bad
        simp only [Bool.or_eq_true] at bad
        intro v
        obtain ⟨_,u,z⟩ := two.mp v
        exact bad.elim u z
      rename_i t
      simp only [Bool.or_eq_true,not_or] at t
      have pass := two.mpr ⟨no,t.1,t.2⟩
      split
      · rename_i bad
        exact ⟨pass,fun v => (three.mp v).2.2.1 bad⟩
      rename_i good
      exact ⟨p,(allIff s).mpr ⟨pass,three.mpr ⟨no,t.1,good,t.2⟩,four.mpr ⟨no,t.1,good,t.2⟩⟩⟩
  · rename_i h
    obtain ⟨_,_,p⟩ := chooseBranch s.set
    exact fun v => h ((firstPass p).mp v).1

end Squares.Small
