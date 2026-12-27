import FinalBand

/-! Proposition 5.1. Convert the four geometric holes to band targets. -/
namespace Squares
open Audit Audit.Greedy
variable {K : ℕ → Prop} {t : ℕ} {m d a i : ℤ}

/-- Two tags meet in the second hole. -/
theorem Plan.secondHole (p : Plan K t m d a i) :
    Span (Supply K m d a i (G t a-a)) (G t a+1) (G t a+2*a-1) := by
  have ht := p.far
  have iu := p.iu
  have il := p.il
  have ha := p.ha
  have v : Len K t := ⟨t,p.top,rfl⟩
  have two : Len K 2 := ⟨2,p.two,rfl⟩
  have s := shiftBand (G t a-a) (flat (m:=m) (d:=d) (q:=0) (j:=(t:ℤ)-2) (a:=a)
      v il le_rfl (by omega) (by omega) (by omega))
  have h := shiftBand (G t a-a) (raised (m:=m) (d:=d) (q:=1) (w:=0) (a:=a)
      two il le_rfl (by decide) (by decide) (by decide))
  refine (joinSpan s h ?_).trim ?_ ?_ <;> rw [Seam.formula] <;> linarith only [ha,iu]

/-- The third hole is the translate of band one. -/
theorem Plan.thirdHole (p : Plan K t m d a i) (iu : i < a-1) :
    Span (Supply K m d a i (G t a-a)) (G t a+3*a-i) (2*G t a+a-1-i) := by
  have := p.pick.numbers
  have s := shiftBand (G t a-a) (p.positive (q:=1) iu le_rfl (by omega))
  norm_num [bandEnd] at s
  exact s.trim (by linarith) (by rw [Seam.formula]; linarith)

variable {g : Grid}

/-- Every hole of every row has a coverage tag under conditions 1 and 2. -/
theorem Model.covered (e : Model g t m d) (r : Layout K t m d) (b : Gaps K g.a) :
    g.Covered K := by
  intro i x il iu xl xu top hole
  obtain ⟨_,_,_,c,l⟩ := e.row
  have ha : 2 ≤ (g.a:ℤ) := by have := g.ha; omega
  have plan : Plan K t m d g.a i := ⟨r,ha,il,by omega,b⟩
  have hd := e.ed
  have hh := e.eh
  unfold D at hd
  unfold H at hh
  have last : i = g.L → x < g.h := by
    intro z; rw [z,g.periodEq] at top; omega
  unfold Grid.Row at hole
  suffices Supply K m d g.a i (G t g.a-g.a) (g.a+x) by
    obtain ⟨q,y,h,s⟩ := this
    have z := e.tag iu s
    rwa [show q*(G t g.a-g.a)+y-g.a = x by omega] at z
  by_cases one : g.a+x ≤ G t g.a-1-i
  · exact ⟨0,g.a+x,by ring,plan.baseBand (by omega) one (by omega)⟩
  have lt : i < (g.a:ℤ)-1 := by omega
  by_cases two : g.a+x ≤ G t g.a+2*g.a-1
  · exact plan.secondHole _ (by omega) two
  by_cases three : g.a+x ≤ 2*G t g.a+g.a-1-i
  · exact plan.thirdHole lt _ (by omega) three
  exact plan.fourth lt _ (by omega) (by have := e.em; omega)

/-- Proposition 5.1, including the stronger row-zero assertion. -/
theorem Model.uniformCoverage (e : Model g t m d) (r : Layout K t m d) (b : Gaps K g.a) :
    FirstCoverage K g.a g.P (squareResidues g.a g.m g.d g.h) ∧
    ∀ n, 2*g.spot+g.a+1 ≤ n → n < g.a+g.m →
      Excluded K (RowZero g.a g.p g.spot g.d) n := by
  have bd := g.ordered
  have coveredAll : FirstCoverage K g.a g.P (squareResidues g.a g.m g.d g.h) := by
    intro n nl nu no
    obtain ⟨j,y,f,jl,ju,yl,yu⟩ := g.coords (x:=(n:ℤ)-g.a) (by omega) (by omega)
    have w : (n:ℤ) = g.a+j*g.m+y := by omega
    obtain ⟨k,v,tag⟩ := e.covered r b j y jl ju yl yu (by omega)
      (fun h => no ((g.rowIff w jl ju yl yu nu).mpr h))
    exact ⟨k,v,(g.tagIff (by have := r.valid k v; omega) w ju yl yu nu).mpr tag⟩
  refine ⟨coveredAll,?_⟩
  intro n nl nu
  have hd := e.row.2.2.1
  have := (g.origin (i:=1) (by omega) (by have := g.bounds; omega)).2.1
  rw [one_mul] at this
  have no : ¬g.Accept n := by
    rw [g.firstRow nu]; unfold RowZero Block Initial; omega
  obtain ⟨k,v,s⟩ := coveredAll n (by omega) (by omega) no
  exact ⟨k,v,monoSum s fun _ l => (g.firstRow (by omega)).mp⟩

end Squares
