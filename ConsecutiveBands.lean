import ActiveBands

/-! Propagate the covered intervals to the maximum length. -/
namespace Squares
variable {K : ℕ → Prop} {t k j : ℕ} {m d a i q : ℤ}

/-- At adjacent lengths the sole possible missing point lies in band 1.
    When it occurs the gap condition guarantees a tag of length k−1. -/
theorem Plan.insert (p : Plan K t m d a i) (l : 1 ≤ q)
    (hk : 5 ≤ k) (w : Consecutive K k j)
    {x : ℤ} (low : bandEnd a i q k < x) (up : x < bandStart a i q j) :
    Band K m d a i q x := by
  have ha := p.ha
  have b := p.jump hk w
  have u := p.gaps k j w hk
  have kl := mul_le_mul_of_nonneg_right (show 5 ≤ (k:ℤ) by omega) (show 0 ≤ 4*a-1 by omega)
  have z : (k:ℤ)*(4*a-1)-4*a-i < x := by
    have r := mul_le_mul_of_nonneg_right (show max 3 q-q ≤ 2 by omega) (show 0 ≤ a by omega)
    unfold bandEnd at low
    linarith only [low,r]
  have hi : x < (j:ℤ)*a-i := by
    unfold bandStart at up; split at up
    · linarith only [up,kl,ha,z]
    exact up
  have e : q = 1 := by
    by_contra h
    have r := mul_le_mul_of_nonneg_right (show max 3 q-q ≤ 1 by omega) (show 0 ≤ a by omega)
    unfold bandEnd at low
    have v : x ≤ (j:ℤ)*a-i-1 := by omega
    linarith only [low,v,b,r,ha]
  subst q
  have v : K (k-1) := by
    by_contra no
    unfold edge at u
    rw [if_neg no,Seam.formula] at u; omega
  have s := flat (m:=m) (d:=d) (a:=a) (q:=1) (j:=(k:ℤ)-2)
    (predLen (by omega : 1 ≤ k) v) p.il (by decide) (by omega) (by omega) (by omega)
  have eq : x = (k:ℤ)*(4*a-1)-4*a+1-i := by omega
  have := p.iu
  exact s x (by linarith only [eq,this]) (by linarith only [eq])

/-- Sweep from an eligible initial length through t. -/
theorem Plan.upToMax (p : Plan K t m d a i) (iu : i < a-1) (l : 1 ≤ q)
    (u : q < m) (v : K k) (hk : 5 ≤ k)
    (act : q = 6 → 7 ≤ k ∧ (K 8 → 8 ≤ k)) :
    Span (Band K m d a i q) (bandStart a i q k) (bandEnd a i q t) := by
  have start (n : ℕ) (h : k ≤ n) (y : K n) :=
    p.active iu l u y (by omega) (fun e => by
      obtain ⟨z,b⟩ := act e
      exact ⟨by omega,fun eight => by have := b eight; omega⟩)
  have step (r s : ℕ) (le : k ≤ r) (w : Consecutive K r s) :
      Span (Band K m d a i q) (bandStart a i q r) (bandStart a i q s-1) := by
    intro x a0 b
    by_cases h : x ≤ bandEnd a i q r
    · exact start r le w.1 x a0 h
    exact p.insert l (by omega) w (by omega) (by omega)
  exact joinSpan (lengthChain _ v step p.top (p.cap k v)) (start t (p.cap k v) p.top) (by omega)

/-- All intermediate bands, including the exceptional start in band 6. -/
theorem Plan.positive (p : Plan K t m d a i) (iu : i < a-1) (l : 1 ≤ q) (u : q < m) :
    Span (Band K m d a i q) ((if q ≤ 3 then 4 else 7)*a-i) (bandEnd a i q t) := by
  have ha := p.ha
  have il := p.il
  have z := p.pick.numbers
  by_cases h : q = 6
  · subst q
    have seven : K 7 := by
      rcases p.pick with c|c|c
      · omega
      · omega
      · exact c.2.2.1
    by_cases b : K 8
    · have r := p.upToMax iu l u b (by decide) (fun _ => ⟨by decide,fun _ => le_rfl⟩)
      have s := raised (m:=m) (d:=d) (a:=a) (q:=6) (k:=7) (w:=0)
        ⟨7,seven,rfl⟩ il (by decide) (by decide) (by decide) (by decide)
      norm_num [bandStart] at r s ⊢
      exact joinSpan s r (by linarith)
    have r := p.upToMax iu l u seven (by decide) (fun _ => ⟨le_rfl,fun c => (b c).elim⟩)
    norm_num [bandStart] at r ⊢; exact r
  have r := p.upToMax iu l u p.five (by decide) (fun e => (h e).elim)
  by_cases b : q ≤ 3
  · have s := raised (m:=m) (d:=d) (a:=a) (q:=q) (k:=4) (w:=0)
      ⟨4,p.four,rfl⟩ il le_rfl (by omega) (by omega) (by omega)
    have v := mul_le_mul_of_nonneg_right (show 1 ≤ 4-q by omega) (show 0 ≤ a-1 by omega)
    have no : ¬4 ≤ q := by omega
    norm_num [bandStart,b,no] at r s ⊢
    exact joinSpan s r (by linarith)
  have yes : 4 ≤ q := by omega
  norm_num [bandStart,b,yes] at r ⊢; exact r

end Squares
