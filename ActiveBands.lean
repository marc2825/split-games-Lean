import UpperSweep

/-! Consecutive allowed lengths in nonterminal positive bands. -/
namespace Squares

def bandStart (a i q : ℤ) (k : ℕ) :=
  if 4 ≤ q ∧ k ≤ 7 then 7*a-i else (k:ℤ)*a-i

def bandEnd (a i q : ℤ) (k : ℕ) :=
  (k:ℤ)*(4*a-1)-2*(max 3 q-q)*a-i

variable {K : ℕ → Prop} {t k : ℕ} {m d a i q : ℤ}

/-- Length 5 starts at 7a−i in bands 4 and 5. -/
theorem Plan.fifth (p : Plan K t m d a i) (iu : i < a-1) (l : 4 ≤ q) (u : q ≤ 5) :
    Span (Band K m d a i q) (7*a-i) (bandEnd a i q 5) := by
  have s := p.translate (q:=q) (k:=5) (w:=1) iu ⟨5,p.five,rfl⟩
    (by decide) u (by decide) (by omega) (by omega) (.inr ⟨4,p.four,rfl⟩)
  exact s.trim (by linarith) (by unfold bandEnd; norm_num)

/-- Complete band interval at one active length. In band 6 start
    from length 8 if present, otherwise from length 7. -/
theorem Plan.active (p : Plan K t m d a i) (iu : i < a-1) (l : 1 ≤ q)
    (u : q < m) (v : K k) (hk : 5 ≤ k)
    (act : q = 6 → 7 ≤ k ∧ (K 8 → 8 ≤ k)) :
    Span (Band K m d a i q) (bandStart a i q k) (bandEnd a i q k) := by
  have z := p.pick.numbers
  have ha := p.ha
  have vk : Len K k := ⟨k,v,rfl⟩
  by_cases small : 4 ≤ q ∧ q ≤ 5 ∧ k ≤ 7
  · obtain ⟨ql,qu,kt⟩ := small
    rw [bandStart,if_pos ⟨ql,kt⟩]
    have s := p.fifth iu ql qu
    by_cases e : k = 5
    · rwa [e]
    have h := p.translate (w:=2) (q:=q) iu vk (by omega) (by omega) (by omega)
      (by omega) (by omega) (.inl (by omega))
    have y := mul_le_mul_of_nonneg_right (show (k:ℤ) ≤ 7 by omega) (show 0 ≤ a by omega)
    refine joinSpan s h ?_
    unfold bandEnd
    rw [max_eq_right (by omega : 3 ≤ q)]
    norm_num; linarith only [ha,y]
  have ok : q = 6 → 7 ≤ k := fun e => (act e).1
  have aux : 3 ≤ (k:ℤ)-q+0 ∨ Len K ((k:ℤ)-1) := by
    by_cases b : 3 ≤ (k:ℤ)-q+0
    · exact .inl b
    right
    by_cases h : q = 6
    · have mm : m = 7 := by omega
      have f : K 7 ∧ (K 6 ∨ K 8) := by
        rcases p.pick with p|p|p
        · omega
        · omega
        · exact p.2.2
      apply predLen (by omega)
      by_cases e : k = 8
      · rw [e]; exact f.1
      have no : ¬ K 8 := fun r => by have := (act h).2 r; omega
      rw [show k = 7 by omega]
      exact f.2.resolve_right no
    have z5 : k = 5 := by omega
    rw [z5]; exact ⟨4,p.four,by decide⟩
  have s := p.translate (w:=0) (q:=q) iu vk (by omega) (by omega)
      le_rfl (by omega) (by omega) aux
  refine s.trim ?_ le_rfl
  simp only [bandStart,mul_zero,add_zero]
  split
  · have : k = 7 := by omega
    rw [this]; norm_num
  exact le_rfl

end Squares
