import Sweep

/-! Single carries in the base band on positive rows. -/
namespace Squares
variable {K : ℕ → Prop} {t : ℕ} {m d a i : ℤ}

/-- The short tags with a single carry. -/
theorem Plan.shortBridges (p : Plan K t m d a i) (ip : 1 ≤ i) :
    Span (Band K m d a i 0) (2*a-i) (2*a-1) ∧
    Span (Band K m d a i 0) (4*a-1-i) (4*a-1) := by
  have ha := p.ha
  have iu := p.iu
  have four : Len K 4 := ⟨4,p.four,rfl⟩
  have five : Len K 5 := ⟨5,p.five,rfl⟩
  rcases p.pick with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,v,y⟩
  · exact ⟨(bridge (w:=2) (a:=a) (m:=6) (d:=0) four ip (by decide) (by decide) (by decide) (by decide) (by decide)).trim (by linarith) (by linarith),
      (joinSpan
        (bridge (w:=2) (a:=a) (m:=6) (d:=0) five ip (by decide) (by decide) (by decide) (by decide) (by decide))
        (bridge (w:=3) (a:=a) (m:=6) (d:=0) four ip (by decide) (by decide) (by decide) (by decide) (by decide))
        (by linarith)).trim (by linarith) (by linarith)⟩
  · exact ⟨(bridge (w:=2) (a:=a) (m:=6) (d:=1) five ip (by decide) (by decide) (by decide) (by decide) (by decide)).trim (by linarith) (by linarith),
      (joinSpan
        (bridge (w:=3) (a:=a) (m:=6) (d:=1) four ip (by decide) (by decide) (by decide) (by decide) (by decide))
        (bridge (w:=3) (a:=a) (m:=6) (d:=1) five ip (by decide) (by decide) (by decide) (by decide) (by decide))
        (by linarith)).trim (by linarith) (by linarith)⟩
  · have seven : Len K 7 := ⟨7,v,rfl⟩
    constructor
    · rcases y with s|e
      · have six : Len K 6 := ⟨6,s,rfl⟩
        exact (bridge (w:=1) (a:=a) (m:=7) (d:=-1) six ip (by decide) (by decide) (by decide) (by decide) (by decide)).trim (by linarith) (by linarith)
      · have eight : Len K 8 := ⟨8,e,rfl⟩
        exact (bridge (w:=0) (a:=a) (m:=7) (d:=-1) eight ip (by decide) (by decide) (by decide) (by decide) (by decide)).trim (by linarith) (by linarith)
    · exact (joinSpan
        (bridge (w:=1) (a:=a) (m:=7) (d:=-1) seven ip (by decide) (by decide) (by decide) (by decide) (by decide))
        (bridge (w:=3) (a:=a) (m:=7) (d:=-1) four ip (by decide) (by decide) (by decide) (by decide) (by decide))
        (by linarith)).trim (by linarith) (by linarith)

/-- For large successor lengths five translates join the previous
    band to the first ordinary tag of the new length. -/
theorem Plan.longBridge (p : Plan K t m d a i) (ip : 1 ≤ i)
    {k : ℤ} (v : Len K k) (kl : 10 ≤ k) :
    Span (Band K m d a i 0) ((k-(m+d))*a-i) (k*a) := by
  have ha := p.ha
  have b := p.pick.numbers
  let l (w : ℤ) := (k+2*w-(m+d))*a-i
  let u (w : ℤ) := (k+2*w-(m+d))*a+(k-m+w)*(a-1)-1
  have s : Span (Band K m d a i 0) (l 0) (u 4) := by
    refine sweep (l:=l) (r:=u) (i:=0) (j:=4) (by decide) ?_ ?_
    · intro w h z; exact bridge v ip (by omega) h (by omega) (by omega) (by omega)
    intro w h z
    have e := mul_le_mul_of_nonneg_right (show 3 ≤ k-m+w by omega) (show 0 ≤ a-1 by omega)
    unfold l u; linarith only [e,ha,ip]
  have r := mul_le_mul_of_nonneg_right (show m+d ≤ 7 by omega) (show 0 ≤ a by omega)
  have w := mul_nonneg (show 0 ≤ k-m+4 by omega) (show 0 ≤ a-1 by omega)
  exact s.trim (by unfold l; linarith) (by unfold u; linarith only [r,w,ha])

end Squares
