import ConsecutiveBands
import BaseBand

/-! Terminal tags and the translates covering the final hole in each row. -/
namespace Squares
variable {K : ℕ → Prop} {t : ℕ} {m d a i q : ℤ}

/-- The last one or two tags reach the exact right endpoint of the row. -/
theorem Plan.terminal (p : Plan K t m d a i) :
    Span (Band K m d a i m) (7*a-i) ((m+d+1)*a) := by
  have il := p.il
  have five : Len K 5 := ⟨5,p.five,rfl⟩
  have four : Len K 4 := ⟨4,p.four,rfl⟩
  rcases p.pick with ⟨rfl,rfl,_⟩|⟨rfl,rfl,v,_⟩|⟨rfl,rfl,v,_⟩
  · exact (raised (q:=6) (w:=1) (a:=a) five il (by decide) (by decide)
      (by decide) (by decide)).trim (by linarith) (by linarith)
  · have seven : Len K 7 := ⟨7,v,rfl⟩
    have s := raised (m:=6) (d:=1) (q:=6) (a:=a) (w:=0)
      seven il le_rfl (by decide) (by decide) (by decide)
    have z := raised (m:=6) (d:=1) (q:=6) (a:=a) (w:=2)
      four il (by decide) (by decide) (by decide) (by decide)
    exact (joinSpan s z (by linarith)).trim (by linarith) (by linarith)
  · have seven : Len K 7 := ⟨7,v,rfl⟩
    exact (raised (q:=7) (w:=0) (a:=a) seven il le_rfl (by decide)
      (by decide) (by decide)).trim (by linarith) (by linarith)

/-- A shifted row coordinate covered in any band. -/
def Supply (K : ℕ → Prop) (m d a i F x : ℤ) :=
  ∃ q y, x = q*F+y ∧ Band K m d a i q y

/-- Translation of a whole tag interval by qF. -/
theorem shiftBand {l u : ℤ} (F : ℤ) (s : Span (Band K m d a i q) l u) :
    Span (Supply K m d a i F) (q*F+l) (q*F+u) := by
  intro x b c; exact ⟨q,x-q*F,by omega,s _ (by omega) (by omega)⟩

/-- The fourth hole, including the start before band 2 and the endpoint
    of the terminal band. -/
theorem Plan.fourth (p : Plan K t m d a i) (iu : i < a-1) :
    Span (Supply K m d a i (G t a-a)) (2*G t a+a+1) (a+M m d t a-1) := by
  let F := G t a-a
  let P := Supply K m d a i F
  have bd := p.pick.numbers
  have ha := p.ha
  have il := p.il
  have ht := p.far
  have vt : Len K t := ⟨t,p.top,rfl⟩
  have f : (t:ℤ)*(4*a-1) = F+7*a-1 := by unfold F; rw [Seam.formula]; ring
  let L (q : ℤ) := q*F+(if q ≤ 3 then 4 else 7)*a-i
  let R (q : ℤ) := q*F+bandEnd a i q t
  have bands : Span P (L 2) (R (m-1)) := by
    refine sweep (l:=L) (r:=R) (i:=2) (j:=m-1) (by omega) ?_ ?_
    · intro q l u
      have w := shiftBand F (p.positive (q:=q) iu (by omega) (by omega))
      unfold L; rw [add_sub_assoc]; exact w
    intro q l u
    unfold R L bandEnd
    by_cases b : q = 2
    · subst q; norm_num; linarith only [f,ha]
    rw [if_neg (by omega : ¬q+1 ≤ 3),max_eq_right (by omega : 3 ≤ q)]
    linarith only [f]
  have endBand := shiftBand F p.terminal
  have full := joinSpan bands endBand (by
    unfold R bandEnd
    rw [max_eq_right (by omega : 3 ≤ m-1)]; linarith only [f])
  have first := shiftBand F (flat (a:=a) (m:=m) (d:=d) (q:=1) (j:=(t:ℤ)-2)
    vt il (by decide) (by omega) (by omega) (by omega))
  refine (joinSpan first full ?_).trim ?_ ?_
  · unfold L; norm_num; linarith only [f,ha]
  · unfold F; rw [Seam.formula]; linarith
  · unfold M F; linarith

end Squares
