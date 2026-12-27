import ExcludeM

/-! The F-band coordinate system of Proposition 5.1. -/
namespace Squares

/-- Hypotheses for a row in the covering argument. -/
structure Plan (K : ℕ → Prop) (t : ℕ) (m d a i : ℤ) : Prop extends Layout K t m d where
  ha : 2 ≤ a
  il : 0 ≤ i
  iu : i ≤ a-1
  gaps : Gaps K a

/-- The constant term A in a band tag. -/
def base (a k j w c m d : ℤ) := (k+2*w-(m+d)*c)*a+j*(3*a-1)

/-- A witness for Y in the translate by qF. All-isolated tags are also
    allowed in the first row. -/
def Band (K : ℕ → Prop) (m d a i q y : ℤ) :=
  ∃ k j b w c : ℤ, Len K k ∧ 0 ≤ j ∧ (j < k ∨ (j = k ∧ i = 0)) ∧
    0 ≤ b ∧ b ≤ k-j ∧ 0 ≤ w ∧ w ≤ k-j ∧ 0 ≤ c ∧ c ≤ i ∧ c < k ∧
    q = b+w-m*c ∧
    let A := base a k j w c m d
    ((b = 0 ∧ A-c ≤ y ∧ y ≤ A+(k-j)*(a-1)-i) ∨
    (0 < b ∧ A-i ≤ y ∧ y ≤ A+(k-j-b)*(a-1)-c))

variable {K : ℕ → Prop} {t : ℕ} {m d a i q k j w : ℤ}

/-- Convert band coverage into the actual tag test of Lemma 2.5. -/
theorem Model.tag {g : Grid} (e : Model g t m d) (iu : i ≤ g.L)
    {y : ℤ} (s : Band K m d g.a i q y) :
    ∃ k, K k ∧ g.Tag k i (q*(G t g.a-g.a)+y-g.a) := by
  obtain ⟨k,j,b,w,c,⟨n,v,rfl⟩,jl,ju,bl,bu,wl,wu,cl,ci,cu,rfl,z⟩ := s
  have h := e.row
  have r : i-c ≤ ((n:ℤ)-j)*g.L := by
    rcases ju with u|⟨u,v⟩
    · have z := mul_le_mul_of_nonneg_right (show 1 ≤ (n:ℤ)-j by omega)
        (show 0 ≤ g.L by omega)
      rw [one_mul] at z; omega
    · rw [u,sub_self,zero_mul]; omega
  refine ⟨n,v,j,b,w,c,jl,by omega,bl,bu,wl,wu,cl,cu,by omega,by omega,?_⟩
  unfold Grid.beta
  rw [e.em,e.eh,e.ed,h.2.2.2.1,h.2.2.2.2]
  unfold M H D
  simp only [base] at z
  rcases z with ⟨rfl,l,u⟩|⟨p,l,u⟩
  · left; refine ⟨rfl,?_,?_⟩ <;> linarith only [l,u]
  · right; refine ⟨p,?_,?_⟩ <;> linarith only [l,u]

/-- Each j at b=c=0 gives a full interval, including the upper endpoint. -/
theorem flat (v : Len K k) (il : 0 ≤ i) (ql : 0 ≤ q) (jl : 0 ≤ j) (ju : j < k)
    (w : q ≤ k-j) :
    Span (Band K m d a i q) ((k+2*q)*a+j*(3*a-1))
      (k*(4*a-1)-2*(k-j-q)*a-i) := by
  intro x l u
  refine ⟨k,j,0,q,0,v,jl,.inl ju,by omega,by omega,ql,w,le_rfl,il,by omega,by ring,?_⟩
  left; refine ⟨rfl,?_,?_⟩ <;> unfold base <;> linarith only [l,u]

/-- A tag with no isolated summands and a positive upper count, at carry zero. -/
theorem raised (v : Len K k) (il : 0 ≤ i) (wl : 0 ≤ w) (wu : w < q) (b : q-w ≤ k)
    (h : w ≤ k) :
    Span (Band K m d a i q) ((k+2*w)*a-i) ((k+2*w)*a+(k-q+w)*(a-1)) := by
  intro x l u
  refine ⟨k,0,q-w,w,0,v,le_rfl,by omega,by omega,by omega,wl,by omega,le_rfl,il,
    by omega,by ring,?_⟩
  right; refine ⟨by omega,?_,?_⟩ <;> unfold base <;> linarith only [l,u]

/-- A carry-one tag returning to band zero. -/
theorem bridge (v : Len K k) (il : 1 ≤ i) (kl : 2 ≤ k) (wl : 0 ≤ w) (wu : w < m)
    (b : m-w ≤ k) (h : w ≤ k) :
    Span (Band K m d a i 0) ((k+2*w-(m+d))*a-i)
      ((k+2*w-(m+d))*a+(k-m+w)*(a-1)-1) := by
  intro x l u
  refine ⟨k,0,m-w,w,1,v,le_rfl,by omega,by omega,by omega,wl,by omega,by omega,
    il,by omega,by ring,?_⟩
  right; refine ⟨by omega,?_,?_⟩ <;> unfold base <;> linarith only [l,u]

end Squares
