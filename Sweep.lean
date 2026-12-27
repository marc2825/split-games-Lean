import Bands

/-! Joining tags, then joining consecutive lengths. -/
namespace Squares

variable {K : ℕ → Prop} {t : ℕ} {m d a i q k : ℤ}

/-- Restrict to any subinterval. -/
theorem Span.trim {P : ℤ → Prop} {l u v w : ℤ} (s : Span P l u) (x : l ≤ v) (y : w ≤ u) :
    Span P v w := fun z a b => s z (x.trans a) (b.trans y)

/-- Last allowed length before an endpoint, starting with an allowed lower bound. -/
theorem previous {l n : ℕ} (hl : K l) (hn : l < n) :
    ∃ r, K r ∧ l ≤ r ∧ r < n ∧ ∀ h, r < h → h < n → ¬ K h := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases a : K n
    · exact ⟨n,a,by omega,by omega,by intros; omega⟩
    have ne : n ≠ l := fun e => a (e ▸ hl)
    obtain ⟨r,v,u,w,z⟩ := ih (by omega)
    refine ⟨r,v,u,by omega,?_⟩
    intro h b c
    by_cases e : h = n
    · rwa [e]
    exact z h b (by omega)

/-- Cover an interval by induction over consecutive allowed lengths. -/
theorem lengthChain {l : ℕ} {P : ℤ → Prop} (start : ℕ → ℤ) (hl : K l)
    (step : ∀ r s, l ≤ r → Consecutive K r s → Span P (start r) (start s-1))
    (ht : K t) (le : l ≤ t) : Span P (start l) (start t-1) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases eq : l = t
    · subst t; intro x a b; omega
    obtain ⟨r,w,u,v,z⟩ := previous hl (show l < t by omega)
    exact joinSpan (ih r v w u) (step r t u ⟨w,ht,v,z⟩) (by omega)

/-- With no upper summand, increase the isolated count until r ordinary
    points remain. For r=3 the last row needs a separate bridge. -/
theorem flatSweep {r : ℤ} (ha : 2 ≤ a) (il : 0 ≤ i) (iu : i ≤ a-1)
    (v : Len K k) (ql : 0 ≤ q) (qr : q ≤ r) (rl : 3 ≤ r) (ru : r ≤ k)
    (ok : i < a-1 ∨ 4 ≤ r) :
    Span (Band K m d a i q) ((k+2*q)*a) (k*(4*a-1)-2*(r-q)*a-i) := by
  let l (j : ℤ) := (k+2*q)*a+j*(3*a-1)
  let u (j : ℤ) := k*(4*a-1)-2*(k-j-q)*a-i
  have s : Span (Band K m d a i q) (l 0) (u (k-r)) := by
    refine sweep (l:=l) (r:=u) (i:=0) (j:=k-r) (by omega) ?_ ?_
    · intro j b c; exact flat v il ql b (by omega) (by omega)
    intro j b c
    unfold l u
    by_cases e : i < a-1
    · have z := mul_le_mul_of_nonneg_right (show 4 ≤ k-j by omega) (show 0 ≤ a-1 by omega)
      have w : i ≤ a-2 := by omega
      linarith only [w,z]
    have z := mul_le_mul_of_nonneg_right (show 5 ≤ k-j by omega) (show 0 ≤ a-1 by omega)
    linarith only [z,iu,ha]
  simpa only [l,u,zero_mul,add_zero,sub_sub_cancel] using s

/-- Integer lift of the length immediately preceding k. -/
theorem predLen {k : ℕ} (h : 1 ≤ k) (v : K (k-1)) : Len K ((k:ℤ)-1) :=
  ⟨k-1,v,by omega⟩

/-- The adjacent length test gives this uniform upper bound on the
    next left endpoint. -/
theorem Plan.jump {h n : ℕ} (p : Plan K t m d a i) (l : 5 ≤ h) (w : Consecutive K h n) :
    (n:ℤ)*a ≤ (h:ℤ)*(4*a-1)-4*a+2 := by
  have := p.gaps h n w l
  have z := edgeLimits K a p.ha h
  rw [Seam.formula] at z; omega

/-- Every sum from the initial block is a tag in band zero of row zero. -/
theorem rowStart {k : ℕ} {x : ℤ} (v : K k) (h : 2 ≤ k) (s : Seam.Reach a k x) :
    Band K m d a 0 0 x := by
  obtain ⟨j,l,u,lo,hi⟩ := s
  refine ⟨k,j,0,0,0,⟨k,v,rfl⟩,l,by omega,le_rfl,by omega,le_rfl,by omega,
    le_rfl,le_rfl,by omega,by ring,?_⟩
  left
  unfold Seam.lo at lo
  unfold Seam.hi at hi
  refine ⟨rfl,?_,?_⟩ <;> unfold base <;> linarith only [lo,hi]

/-- In row zero the adjacent length bound joins the initial blocks
    all the way to g−1, accounting for the optional predecessor length. -/
theorem Plan.startTail (p : Plan K t m d a 0) :
    Span (Band K m d a 0 0) (5*a) (G t a-1) := by
  have ha := p.ha
  have ht := p.far
  have cover (k : ℕ) (l : 5 ≤ k) (v : K k) :
      Span (Band K m d a 0 0) ((k:ℤ)*a) (edge K a k-1) := by
    intro x xl xu
    obtain ⟨j,w,b⟩ := edgeFill ha (by omega) v x xl xu
    exact rowStart w (p.valid j w) b
  have s := lengthChain (fun n => (n:ℤ)*a) p.five
    (fun r s l w => (cover r l w.1).trim le_rfl (by have := p.gaps r s w l; dsimp only; omega))
    p.top (by omega)
  have endPoint := cover t (by omega) p.top
  dsimp only at s
  have z := joinSpan s endPoint (by omega)
  rw [show edge K a t = G t a by unfold edge; exact if_neg p.last] at z
  exact z

end Squares
