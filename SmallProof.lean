import SmallTable

/-! Reduce the gap tests on sets through 16 to a single small successor. -/
namespace Squares.Small
variable {s : Flags} {m d : ℤ} {a : ℕ}

/-- Boolean test for a successor of 5 no larger than 14. -/
theorem earlyIff (s : Flags) :
    s.early = true ↔ ∃ n, s.set n ∧ 6 ≤ n ∧ n ≤ 14 := by
  simp only [Flags.early,Bool.or_eq_true]
  constructor
  · intro h
    rcases h with (((((((v|v)|v)|v)|v)|v)|v)|v)|v
    · exact ⟨6,v,by decide,by decide⟩
    · exact ⟨7,v,by decide,by decide⟩
    · exact ⟨8,v,by decide,by decide⟩
    · exact ⟨9,v,by decide,by decide⟩
    · exact ⟨10,v,by decide,by decide⟩
    · exact ⟨11,v,by decide,by decide⟩
    · exact ⟨12,v,by decide,by decide⟩
    · exact ⟨13,v,by decide,by decide⟩
    · exact ⟨14,v,by decide,by decide⟩
  · rintro ⟨n,w,l,u⟩
    rcases (show n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [Flags.set,Flags.get] at w <;> simp [w]

/-- For a structurally valid set the first numerical gap test is necessary. -/
theorem earlyNecessary (r : Layout s.set s.top m d) (h : Gaps s.set 2) :
    s.early = true := by
  rw [earlyIff]
  by_contra no
  have ht := r.far
  have l : 14 < s.top := by
    by_contra b; exact no ⟨s.top,r.top,by omega,by omega⟩
  have c : Consecutive s.set 5 s.top := by
    refine ⟨r.five,r.top,by omega,?_⟩
    intro j low high v
    have := (included s).2.2.2 _ r.top
    by_cases w : j ≤ 14
    · exact no ⟨j,v,by omega,w⟩
    exact r.last ((show j = s.top-1 by omega) ▸ v)
  have z := h _ _ c (by decide)
  unfold edge at z; rw [if_pos (show s.set (5-1) from r.four)] at z
  norm_num [G] at z; omega

/-- Any selected successor of 5 at most 14 suffices for all gaps at 2. -/
theorem earlySufficient (f : s.set 5) (v : s.early = true) : Gaps s.set 2 := by
  obtain ⟨r,w,l,u⟩ := (earlyIff _).mp v
  rintro i j ⟨_,h,b,c⟩ hi
  have cap := ((included s).2.2.2 j h).2
  by_cases e : i = 5
  · subst i
    have : r ≤ 14 := u
    have jj : j ≤ r := by by_contra z; exact c r (by omega) (by omega) w
    unfold edge; rw [if_pos (show s.set (5-1) from (included s).2.1)]
    norm_num [G]; omega
  by_cases e : i = 6
  · subst i
    unfold edge; rw [if_pos (show s.set (6-1) from f)]
    norm_num [G]; omega
  apply le_trans _ (edgeLimits s.set 2 (by decide) i).1
  unfold G; omega

/-- Eliminate the maximum computation using the upper bound property. -/
theorem topIff (s : Flags) : s.topOK = true ↔ 7 ≤ s.top ∧ ¬ s.set (s.top-1) := by
  have f := family s
  have hi := ((included s).2.2.2 _ f.top).2
  have h (k : ℕ) (u : s.top ≤ k) :
      s.get k = true ↔ s.top = k :=
    ⟨fun v => by have := f.cap k v; omega,fun e => (e ▸ f.top : s.set k)⟩
  unfold Flags.topOK
  have q16 : s.b16 = true ↔ s.top = 16 := h 16 (by omega)
  by_cases e16 : s.top = 16
  · rw [if_pos (q16.mpr e16),e16]
    norm_num [Flags.set,Flags.get]
  rw [if_neg (mt q16.mp e16)]
  have q15 : s.b15 = true ↔ s.top = 15 := h 15 (by omega)
  by_cases e15 : s.top = 15
  · rw [if_pos (q15.mpr e15),e15]
    norm_num [Flags.set,Flags.get]
  rw [if_neg (mt q15.mp e15)]
  have q14 : s.b14 = true ↔ s.top = 14 := h 14 (by omega)
  by_cases e14 : s.top = 14
  · rw [if_pos (q14.mpr e14),e14]
    norm_num [Flags.set,Flags.get]
  rw [if_neg (mt q14.mp e14)]
  have q13 : s.b13 = true ↔ s.top = 13 := h 13 (by omega)
  by_cases e13 : s.top = 13
  · rw [if_pos (q13.mpr e13),e13]
    norm_num [Flags.set,Flags.get]
  rw [if_neg (mt q13.mp e13)]
  have q12 : s.b12 = true ↔ s.top = 12 := h 12 (by omega)
  by_cases e12 : s.top = 12
  · rw [if_pos (q12.mpr e12),e12]
    norm_num [Flags.set,Flags.get]
  rw [if_neg (mt q12.mp e12)]
  have q11 : s.b11 = true ↔ s.top = 11 := h 11 (by omega)
  by_cases e11 : s.top = 11
  · rw [if_pos (q11.mpr e11),e11]
    norm_num [Flags.set,Flags.get]
  rw [if_neg (mt q11.mp e11)]
  have q10 : s.b10 = true ↔ s.top = 10 := h 10 (by omega)
  by_cases e10 : s.top = 10
  · rw [if_pos (q10.mpr e10),e10]
    norm_num [Flags.set,Flags.get]
  rw [if_neg (mt q10.mp e10)]
  have q9 : s.b9 = true ↔ s.top = 9 := h 9 (by omega)
  by_cases e9 : s.top = 9
  · rw [if_pos (q9.mpr e9),e9]
    norm_num [Flags.set,Flags.get]
  rw [if_neg (mt q9.mp e9)]
  have q8 : s.b8 = true ↔ s.top = 8 := h 8 (by omega)
  by_cases e8 : s.top = 8
  · rw [if_pos (q8.mpr e8),e8]
    norm_num [Flags.set,Flags.get]
  rw [if_neg (mt q8.mp e8)]
  have q7 : s.b7 = true ↔ s.top = 7 := h 7 (by omega)
  by_cases e7 : s.top = 7
  · rw [if_pos (q7.mpr e7),e7]
    norm_num [Flags.set,Flags.get]
  rw [if_neg (mt q7.mp e7)]
  have : ¬ 7 ≤ s.top := by omega
  simp [this]

/-- Core membership means exactly condition 1 and all gaps at 2. -/
theorem coreIff (p : Choice s.set m d) :
    s.core = true ↔ Layout s.set s.top m d ∧ Gaps s.set 2 := by
  simp only [Flags.core,Bool.and_eq_true,topIff]
  constructor
  · rintro ⟨⟨v,e⟩,l,z⟩
    exact ⟨⟨family s,(included s).1,(included s).2.1,v,l,z,p⟩,earlySufficient v e⟩
  · rintro ⟨r,h⟩
    exact ⟨⟨r.five,earlyNecessary r h⟩,r.far,r.last⟩

/-- At every threshold at least two, retain the core and test only
    collisions if membership at two is also required. -/
theorem coreAndClear (p : Choice s.set m d) (ha : 2 ≤ a) :
    s.core = true ∧ Clear s.set m d a ↔ s.core = true ∧ Member s.set a := by
  rw [classification (family s) p ha,checksIff]
  constructor
  · rintro ⟨u,c⟩
    obtain ⟨r,h⟩ := (coreIff p).mp u
    exact ⟨u,r,c,fun i j w l => gapMono l ha (h i j w l)⟩
  · exact fun h => ⟨h.1,h.2.2.1⟩

/-- The first threshold is accepted exactly when both tests pass. -/
theorem firstPass (p : Choice s.set m d) :
    Member s.set 2 ↔ s.core = true ∧ Clear s.set m d 2 := by
  rw [classification (family s) p (by decide : 2 ≤ 2),checksIff]
  exact ⟨fun ⟨r,c,h⟩ => ⟨(coreIff p).mpr ⟨r,h⟩,c⟩,
    fun ⟨u,c⟩ => ⟨((coreIff p).mp u).1,c,((coreIff p).mp u).2⟩⟩

end Squares.Small
