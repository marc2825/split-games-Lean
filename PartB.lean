import ForcedSpacing

/-! Classification without length 3, Theorem 1.1(b). -/
namespace Squares
open Audit.Greedy
variable {K : ℕ → Prop} {t a b : ℕ} {m d : ℤ}

/-- Sufficiency for each specific admissible model. -/
theorem Model.greedy {g : Grid} (e : Model g t m d) (r : Layout K t m d)
    (h : Checks K m d g.a) : Audit.Greedy.W K g.a = g.Accept := by
  obtain ⟨u,w⟩ := checksIff.mp h
  have hh : 1 ≤ g.h := by have := g.bounds; omega
  exact (twoSquareCriterion g.ha hh r.valid).mpr
    ⟨(e.clearIff r).mpr u,(e.uniformCoverage r w).1⟩

/-- Necessity for any grid realizing the greedy set, including the
    coefficient identities. No branch or spacing is presumed for this grid. -/
theorem Grid.necessary (g : Grid) (f : Family K t) (p : Choice K m d)
    (h : Audit.Greedy.W K g.a = g.Accept) :
    Layout K t m d ∧ Checks K m d g.a ∧ Model g t m d := by
  have law := canonical (by have := g.ha; omega : 1 ≤ g.a) f.valid
  rw [h] at law
  have r := g.layout f law p
  have e := g.forcedSpacing law r
  exact ⟨r,checksIff.mpr ⟨(e.clearIff r).mp (fun _ v => g.collisionFree f law v),
    g.necessaryGaps f law⟩,e⟩

/-- Theorem 1.1(b) with the branch determined by the length set. -/
theorem classification (f : Family K t) (p : Choice K m d) (ha : 2 ≤ a) :
    Member K a ↔ Layout K t m d ∧ Checks K m d a := by
  constructor
  · rintro ⟨g,rfl,h⟩
    obtain ⟨r,c,_⟩ := g.necessary f p h
    exact ⟨r,c⟩
  · rintro ⟨r,c⟩
    obtain ⟨g,rfl,e⟩ := modelExists r ha
    exact ⟨g,rfl,e.greedy r c⟩

/-- Branch-free form of Theorem 1.1(b). The right-hand side involves
    the three arithmetic conditions and no greedy-set or grid assumptions. -/
theorem classificationNoThree (f : Family K t) (ha : 2 ≤ a) :
    Member K a ↔ ∃ m d, Layout K t m d ∧ Checks K m d a := by
  constructor
  · intro h
    obtain ⟨m,d,p⟩ := chooseBranch K
    exact ⟨m,d,(classification f p ha).mp h⟩
  · rintro ⟨m,d,r,c⟩; exact (classification f r.pick ha).mpr ⟨r,c⟩

/-- The arithmetic conditions give a unique realizing triple with the
    prescribed coefficients, among all admissible triples. -/
theorem classificationUnique (ha : 2 ≤ a) (r : Layout K t m d) (h : Checks K m d a) :
    ∃ g : Grid, g.a = a ∧ Model g t m d ∧ Audit.Greedy.W K a = g.Accept ∧
      ∀ z : Grid, z.a = a → Audit.Greedy.W K a = z.Accept → z = g := by
  obtain ⟨g,rfl,e⟩ := modelExists r ha
  have w := e.greedy r h
  exact ⟨g,rfl,e,w,fun z l v => uniqueGrid r.valid l (by rwa [l]) w⟩

/-- Constancy of actual threshold membership once 4a and 4b reach t. -/
theorem stableMembership (f : Family K t) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ta : t ≤ 4*a) (tb : t ≤ 4*b) : Member K a ↔ Member K b := by
  obtain ⟨m,d,p⟩ := chooseBranch K
  rw [classification f p ha,classification f p hb]
  apply and_congr_right
  intro _
  exact stableChecks (t:=t) p.numbers.1 (fun k v => f.limits ⟨k,v,rfl⟩)
    (by omega) (by omega) (by omega) (by omega)

end Squares
