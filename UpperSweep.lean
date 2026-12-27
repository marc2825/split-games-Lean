import Sweep

/-! The sweep through the translation count in bands 1 through m−1. -/
namespace Squares
variable {K : ℕ → Prop} {t : ℕ} {m d a i q k w : ℤ}

/-- From translation count w to the next start. If there are fewer than
    three free lower points, insert the tag with length k−1 and count w+1. -/
theorem Plan.oneStep (p : Plan K t m d a i)
    (v : Len K k) (qk : q ≤ k)
    (wl : 0 ≤ w) (wu : w < q-1) (width : 1 ≤ k-q+w)
    (aux : 3 ≤ k-q+w ∨ Len K (k-1)) :
    Span (Band K m d a i q) ((k+2*w)*a-i) ((k+2*(w+1))*a-i-1) := by
  have ha := p.ha
  have il := p.il
  have s := raised (m:=m) (d:=d) (a:=a) (q:=q) v il wl (by omega) (by omega) (by omega)
  rcases aux with wide|pred
  · have h := mul_le_mul_of_nonneg_right wide (show 0 ≤ a-1 by omega)
    exact s.trim le_rfl (by linarith only [h,ha,il])
  have z := raised (m:=m) (d:=d) (a:=a) (q:=q) (w:=w+1) pred il
    (by omega) (by omega) (by omega) (by omega)
  have h := mul_le_mul_of_nonneg_right width (show 0 ≤ a-1 by omega)
  exact joinSpan s (z.trim le_rfl (by linarith only [h,il])) (by linarith only [h,il])

/-- A whole length, from a chosen starting count to the final isolated
    count with max(3,q) ordinary points. -/
theorem Plan.translate (p : Plan K t m d a i) (iu : i < a-1)
    (v : Len K k) (hk : 5 ≤ k) (qk : q ≤ k)
    (wl : 0 ≤ w) (wu : w < q) (width : 1 ≤ k-q+w)
    (aux : 3 ≤ k-q+w ∨ Len K (k-1)) :
    Span (Band K m d a i q) ((k+2*w)*a-i) (k*(4*a-1)-2*(max 3 q-q)*a-i) := by
  have ha := p.ha
  have il := p.il
  have last := flatSweep (m:=m) (d:=d) (r:=max 3 q) ha il p.iu v
    (q:=q) (by omega) (by omega) (by omega) (by omega) (.inl iu)
  have s := raised (m:=m) (d:=d) (a:=a) (q:=q) (w:=q-1) v il
    (by omega) (by omega) (by omega) (by omega)
  have h := mul_le_mul_of_nonneg_right (show 4 ≤ k-1 by omega) (show 0 ≤ a-1 by omega)
  have e := joinSpan s last (by linarith only [h,ha])
  let L (j : ℤ) := (k+2*j)*a-i
  let U (j : ℤ) := if j = q-1 then k*(4*a-1)-2*(max 3 q-q)*a-i else L (j+1)-1
  have z : Span (Band K m d a i q) (L w) (U (q-1)) := by
    refine sweep (l:=L) (r:=U) (i:=w) (j:=q-1) (by omega) ?_ ?_
    · intro j l u
      unfold U; split
      · rename_i b; rw [b]; exact e
      refine p.oneStep v qk (by omega) (by omega) (by omega) ?_
      rcases aux with h|h
      · left; omega
      · exact .inr h
    intro j _ u
    unfold U; rw [if_neg (ne_of_lt u)]; omega
  simpa only [U,if_pos rfl,L] using z

end Squares
