import SmallSound

/-! Classification of all the prescribed inputs, including the family (9.2). -/
namespace Squares.Small
open Result
variable {s : Flags}

/-- A set with two different outcomes would either have contradictory
    membership tests or belong to two distinct branches. -/
theorem exclusive {x y : Result} (l : Meaning s x) (u : Meaning s y) : x = y := by
  cases x <;> cases y <;> first
    | rfl
    | (simp only [Meaning,allIff] at l u; exact False.elim (by
        first | (have := uniqueBranch l.1 u.1; omega) | tauto))

/-- The fibers being counted are precisely the six mathematical classes. -/
theorem fiber (s : Flags) (r : Result) : status s = r ↔ Meaning s r :=
  ⟨fun e => e ▸ sound s,exclusive (sound s)⟩

/-- The family in (9.2). The two optional subsets are expressed by
    pointwise bounds on their elements. -/
def Explicit (s : Flags) :=
  ∃ (t : ℕ) (J E : ℕ → Prop), 10 ≤ t ∧ t ≤ 16 ∧ (∃ k, J k) ∧
    (∀ k, J k → k = 6 ∨ k = 8) ∧ (∀ k, E k → 10 ≤ k ∧ k ≤ t-2) ∧
    ∀ k, s.set k ↔ k = 2 ∨ k = 4 ∨ k = 5 ∨ k = 7 ∨ k = t ∨ J k ∨ E k

/-- Unpack the two optional subsets from the structural conditions. -/
theorem explicitIff (s : Flags) : Third s.set s.top ↔ Explicit s := by
  constructor
  · intro f
    have h := f.ten
    have v := ((included s).2.2.2 _ f.top).2
    refine ⟨s.top,fun n => s.set n ∧ (n = 6 ∨ n = 8),
      fun n => s.set n ∧ 10 ≤ n ∧ n ≤ s.top-2,h,v,?_,fun _ p => p.2,fun _ p => p.2,?_⟩
    · rcases f.extra with u|u
      · exact ⟨6,u,.inl rfl⟩
      · exact ⟨8,u,.inr rfl⟩
    intro n
    constructor
    · intro c
      have := f.cap n c
      have := f.valid n c
      have : n ≠ 3 := fun e => f.three (e ▸ c)
      have : n ≠ 9 := fun e => f.nine (e ▸ c)
      have : n ≠ s.top-1 := fun e => f.last (e ▸ c)
      simp only [c,true_and]; omega
    rintro (rfl|rfl|rfl|rfl|rfl|w|w)
    · exact f.two
    · exact f.four
    · exact f.five
    · exact f.seven
    · exact f.top
    · exact w.1
    · exact w.1
  · rintro ⟨t,J,E,l,_,⟨k,w⟩,j,e,u⟩
    have f := family s
    have b := f.cap t ((u t).mpr (by omega))
    have ht : s.top = t := by
      rcases (u s.top).mp f.top with y|y|y|y|y|y|y
      all_goals first | omega | (have := j _ y; omega) | (have := e _ y; omega)
    refine ⟨f,(included s).1,(included s).2.1,(u 5).mpr (by omega),
      (u 7).mpr (by omega),?_,?_,?_⟩
    · have m := (u k).mpr (.inr (.inr (.inr (.inr (.inr (.inl w))))))
      rcases j k w with rfl|rfl
      · exact .inl m
      · exact .inr m
    · rw [u]; rintro (z|z|z|z|z|z|z)
      all_goals first | omega | (have := j _ z; omega) | (have := e _ z; omega)
    rw [u]; rintro (z|z|z|z|z|z|z)
    all_goals first | omega | (have := j _ z; omega) | (have := e _ z; omega)

/-- Exactly the explicit third-branch family passes every threshold there. -/
theorem thirdExplicit (s : Flags) : status s = third ↔ Explicit s := by
  rw [fiber,← explicitIff]
  constructor
  · exact fun h => ((thirdIff (family s) (by decide : 2 ≤ 2)).mp ⟨h.1,h.2 2 le_rfl⟩).1
  intro h
  have p : Choice s.set 7 (-1) := .inr (.inr ⟨rfl,rfl,h.seven,h.extra⟩)
  have early := (earlyIff s).mpr ⟨7,h.seven,by decide,by decide⟩
  have g := earlySufficient h.five early
  exact ⟨p,fun n hn => ((thirdIff (family s) hn).mpr
    ⟨h,fun i j w l => gapMono l hn (g i j w l)⟩).2⟩

/-- Proposition 9.2. All 4096 assignments are in bijection with the input
    sets. Each outcome class has the stated meaning and cardinality. -/
theorem through16 :
    (∀ K, Universe K ↔ ∃! s : Flags, s.set = K) ∧
    (∀ s r, status s = r ↔ Meaning s r) ∧
    (∀ s, status s = third ↔ Explicit s) ∧
    cube (fun _ => 1) = 4096 ∧
    count first + count second + count third = 307 ∧
    count first + count second = 115 ∧ count third = 192 ∧
    count fail2 + count fail3 + count fail4 = 3789 ∧
    count fail2 = 3681 ∧ count fail3 = 106 ∧ count fail4 = 2 := by
  refine ⟨fun _ => ⟨enumerate,?_⟩,fiber,thirdExplicit,?_,?_⟩
  · rintro ⟨s,rfl,_⟩; exact included s
  · decide +kernel
  have := histogram
  omega

end Squares.Small
