import Maxima

/-! Universal bound for arbitrary ordered sets on the third branch. -/
namespace Squares
variable {K : ℕ → Prop} {t a n i j : ℕ} {f : ℕ → ℕ}

/-- In a strictly increasing enumeration, value inequalities imply index inequalities. -/
theorem Ordered.reflect (s : Ordered K n f) (l : i < n) (h : f i < f j) : i < j := by
  by_contra u
  by_cases e : j = i
  · rw [e] at h; omega
  have := s.strict j i (by omega) l; omega

/-- The five small compulsory lengths bound rank five by 8. -/
theorem Ordered.fifth (s : Ordered K n f) (h : Third K t) (l : 5 < n) :
    5 ≤ f 4 ∧ f 4 ≤ 8 := by
  have u := h.valid _ ((s.image _).mpr ⟨0,by omega,rfl⟩)
  have r0 := s.strict 0 1 (by omega) (by omega)
  have r1 := s.strict 1 2 (by omega) (by omega)
  have r2 := s.strict 2 3 (by omega) (by omega)
  have r3 := s.strict 3 4 (by omega) (by omega)
  refine ⟨by omega,?_⟩
  by_contra big
  obtain ⟨b,v,e⟩ := (s.image _).mp h.two
  obtain ⟨c,w,d⟩ := (s.image _).mp h.four
  obtain ⟨x,y,z⟩ := (s.image _).mp h.five
  obtain ⟨p,q,r⟩ := (s.image _).mp h.seven
  have bc := s.reflect (j:=c) v (by omega)
  have cx := s.reflect (j:=x) w (by omega)
  rcases h.extra with six|eight
  · obtain ⟨g,j,k⟩ := (s.image _).mp six
    have := s.reflect (j:=g) y (by omega)
    have := s.reflect (j:=p) j (by omega)
    have := s.reflect (j:=4) q (by omega)
    omega
  · obtain ⟨g,j,k⟩ := (s.image _).mp eight
    have := s.reflect (j:=p) y (by omega)
    have := s.reflect (j:=g) q (by omega)
    have := s.reflect (j:=4) j (by omega)
    omega

/-- At equality the penultimate rank is too small to yield a bonus.
    Below equality, even the largest bonus is dominated by the next bound. -/
theorem rankEdge {v x y u : ℕ} (ha : 2 ≤ a) (l : x ≤ u)
    (h : Consecutive K v x) (b : v+2 ≤ u)
    (w : (y:ℤ)*a ≤ edge K a x) : (y:ℤ)*a ≤ G u a := by
  by_cases e : x = u
  · subst x
    have no := h.2.2.2 (u-1) (by omega) (by omega)
    unfold edge at w; rwa [if_neg no] at w
  have z := (edgeLimits K a (by omega) x).2
  rw [Seam.formula] at z ⊢
  have r := mul_le_mul_of_nonneg_right (show (x:ℤ)+1 ≤ u by omega)
    (show 0 ≤ 4*(a:ℤ)-1 by omega)
  linarith only [z,w,r,show 2 ≤ (a:ℤ) by omega]

/-- Bound every rank from the sixth onward by the corresponding peak. -/
theorem Ordered.rankBound (s : Ordered K n f) (h : Third K t) (ha : 2 ≤ a) (b : Gaps K a)
    (l : 5+j < n) : f (5+j) ≤ peak a j ∧ f (4+j)+2 ≤ peak a j := by
  have low (i : ℕ) (lo : 4 ≤ i) (hi : i < n) : 5 ≤ f i := by
    have r := (s.fifth h (by omega)).1
    by_cases e : i = 4
    · rwa [e]
    have := s.strict 4 i (by omega) hi; omega
  induction j with
  | zero =>
    obtain ⟨u,v⟩ := s.fifth h (by omega)
    have x := b _ _ (s.adjacent (by omega : 4+1 < n)) u
    have z := (edgeLimits K a (by omega) (f 4)).2
    have r := mul_le_mul_of_nonneg_right (show (f 4:ℤ) ≤ 8 by omega)
      (show 0 ≤ 4*(a:ℤ)-1 by omega)
    have start := firstPeak ha
    refine ⟨Int.ofNat_le.mp ((start.2 _).mpr ?_),by change f 4+2 ≤ peak a 0; omega⟩
    rw [Seam.formula] at z ⊢
    linarith only [x,z,r]
  | succ j ih =>
    obtain ⟨x,y⟩ := ih (by omega)
    have z := s.adjacent (by omega : 4+j+1 < n)
    rw [show 4+j+1 = 5+j by omega] at z
    have w := b _ _ (s.adjacent (by omega : 5+j+1 < n)) (low _ (by omega) (by omega))
    obtain ⟨_,r,u⟩ := peakStep ha j
    rw [← Nat.add_assoc,← Nat.add_assoc,show 4+j+1 = 5+j by omega]
    exact ⟨Int.ofNat_le.mp ((u _).mpr (rankEdge ha x z y w)),by omega⟩

/-- Universal upper bound in Corollary 8.3, indexed by cardinality 6+n. -/
theorem thirdBound (ha : 2 ≤ a) (s : Sized K (6+n)) (h : Family K t)
    (pick : Choice K 7 (-1)) (v : Member K a) : t ≤ peak a n := by
  obtain ⟨f,r⟩ := s
  obtain ⟨u,b⟩ := (thirdIff h ha).mp ⟨pick,v⟩
  have z := (r.rankBound u ha b (by omega : 5+n < 6+n)).1
  obtain ⟨i,l,e⟩ := (r.image _).mp h.top
  by_cases eq : i = 5+n
  · rw [eq] at e; omega
  have := r.strict i (5+n) (by omega) (by omega)
  omega

end Squares
