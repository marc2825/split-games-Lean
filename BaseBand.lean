import Bridges

/-! The complete sweep of the base band in Proposition 5.1. -/
namespace Squares
variable {K : ℕ → Prop} {t : ℕ} {m d a i : ℤ}

/-- The ordinary tags of a length k reach kp−8a−i on every row. -/
theorem Plan.baseFour (p : Plan K t m d a i) {k : ℤ} (v : Len K k) (hk : 5 ≤ k) :
    Span (Band K m d a i 0) (k*a) (k*(4*a-1)-8*a-i) := by
  have z := flatSweep (m:=m) (d:=d) (r:=4) p.ha p.il p.iu v (q:=0)
    le_rfl (by decide) (by decide) (by omega) (.inr le_rfl)
  exact z.trim (by linarith) (by linarith)

/-- Successive lengths join even on the last row. -/
theorem Plan.baseStep (p : Plan K t m d a i) (ip : 1 ≤ i)
    {k j : ℕ} (l : 5 ≤ k) (w : Consecutive K k j) :
    Span (Band K m d a i 0) ((k:ℤ)*a) ((j:ℤ)*a-1) := by
  have s := p.baseFour ⟨k,w.1,rfl⟩ (by omega)
  have ha := p.ha
  have bd := p.iu
  by_cases h : 10 ≤ (j:ℤ)
  · have r := p.longBridge ip ⟨j,w.2.1,rfl⟩ h
    have u := p.jump l w
    have z := mul_le_mul_of_nonneg_right (p.pick.numbers.2.2.2.1) (show 0 ≤ a by omega)
    exact joinSpan s (r.trim le_rfl (sub_le_self _ (by decide : (0:ℤ) ≤ 1))) (by linarith only [z,u,ha])
  have r := mul_le_mul_of_nonneg_right (show (j:ℤ) ≤ 9 by omega) (show 0 ≤ a by omega)
  have z := mul_le_mul_of_nonneg_right (show 5 ≤ (k:ℤ) by omega) (show 0 ≤ 4*a-1 by omega)
  exact s.trim le_rfl (by linarith only [z,r,bd,ha])

/-- At i=L a single carry-one tag supplies the missing integer in the
    sweep of length t. -/
theorem Plan.lastBridge (p : Plan K t m d a i) (e : i = a-1) :
    Band K m d a i 0 ((t:ℤ)*(4*a-1)-8*a-i+1) := by
  have ht := p.far
  have ha := p.ha
  have b := p.pick.numbers
  refine ⟨t,(t:ℤ)-m,0,m,1,⟨t,p.top,rfl⟩,by omega,by omega,le_rfl,by omega,
    by omega,by omega,by omega,by omega,by omega,by ring,?_⟩
  left
  refine ⟨rfl,?_,?_⟩ <;> unfold base <;>
    rcases b.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith only [e,ha]

/-- Complete the sweep at the maximum length. -/
theorem Plan.baseLast (p : Plan K t m d a i) :
    Span (Band K m d a i 0) ((t:ℤ)*a) (G t a-1-i) := by
  have ht := p.far
  have ha := p.ha
  have v : Len K t := ⟨t,p.top,rfl⟩
  rw [Seam.formula]
  have z := p.baseFour v (by omega)
  have r := flat (a:=a) (m:=m) (d:=d) (q:=0) (j:=(t:ℤ)-3) v p.il le_rfl
    (by omega) (by omega) (by omega)
  intro x l u
  by_cases h : x ≤ (t:ℤ)*(4*a-1)-8*a-i
  · exact z x l h
  have := p.iu
  by_cases eq : x = (t:ℤ)*(4*a-1)-8*a-i+1 ∧ i = a-1
  · rw [eq.1]; exact p.lastBridge eq.2
  apply r x
  · have : (t:ℤ)*(4*a-1)-8*a-i+1 < x ∨ i < a-1 := by omega
    rcases this with b|b <;> linarith
  · linarith only [u]

/-- Hole 1, including the last row and the exception p in row zero. -/
theorem Plan.baseBand (p : Plan K t m d a i) {x : ℤ} (l : 2*a-i ≤ x)
    (u : x ≤ G t a-1-i) (ne : i = 0 → x ≠ 4*a-1) : Band K m d a i 0 x := by
  have ha := p.ha
  have iu := p.iu
  have il := p.il
  have ht := p.far
  have easy {k : ℤ} (v : Len K k) (w : 1 ≤ k) :
      Span (Band K m d a i 0) (k*a) (k*(2*a-1)-i) :=
    (flat (j:=0) (a:=a) v il (by omega) le_rfl (by omega) (by omega)).trim
      (by linarith) (by linarith)
  by_cases lo : x < 5*a
  · have one := easy (k:=2) ⟨2,p.two,rfl⟩ (by decide)
    have two := easy (k:=4) ⟨4,p.four,rfl⟩ (by decide)
    by_cases b : 2*a ≤ x ∧ x ≤ 4*a-2-i
    · exact one x b.1 (by omega)
    by_cases c : 4*a ≤ x
    · exact two x c (by omega)
    have ip : 1 ≤ i := by omega
    obtain ⟨v,w⟩ := p.shortBridges ip
    by_cases d : x < 2*a
    · exact v x l (by omega)
    exact w x (by omega) (by omega)
  by_cases z : i = 0
  · subst i; exact p.startTail x (by omega) (by omega)
  have s := lengthChain (fun n => (n:ℤ)*a) p.five
    (fun _ _ h v => p.baseStep (by omega) h v) p.top (by omega)
  dsimp only at s
  exact joinSpan s p.baseLast (by omega) x (by norm_num; omega) u

end Squares
