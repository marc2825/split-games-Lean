import Audit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Mover-splits mex and basic sumset identities. -/
namespace Audit

/-- Combine independent choices in each slot of a repeated sum. -/
theorem blend {P Q V : ℕ → Prop} {b k x y : ℕ}
    (f : ∀ i j, P i → Q j → V (i*b+j)) (s : SumOf P k x) (t : SumOf Q k y) :
    SumOf V k (x*b+y) := by
  induction k generalizing x y with
  | zero => simp [SumOf] at s t; simp [SumOf,s,t]
  | succ k ih =>
    obtain ⟨a,c,rfl,ha,hc⟩ := s
    obtain ⟨d,e,rfl,hd,he⟩ := t
    exact ⟨a*b+d,c*b+e,by ring,f a d ha hd,ih hc he⟩

/-- Decompose a sum into independent sums of the two coordinates. -/
theorem unblend {P Q V : ℕ → Prop} {b k n : ℕ}
    (f : ∀ i, V i → ∃ a d, P a ∧ Q d ∧ i = a*b+d) (s : SumOf V k n) :
    ∃ x y, SumOf P k x ∧ SumOf Q k y ∧ n = x*b+y := by
  induction k generalizing n with
  | zero => exact ⟨0,0,rfl,rfl,by simp [SumOf] at s; simp [s]⟩
  | succ k ih =>
    obtain ⟨a,c,rfl,ha,hc⟩ := s
    obtain ⟨p,q,hp,hq,rfl⟩ := f a ha
    obtain ⟨x,y,hx,hy,rfl⟩ := ih hc
    exact ⟨p+x,q+y,⟨_,_,rfl,hp,hx⟩,⟨_,_,rfl,hq,hy⟩,by ring⟩

/-- A common multiple of a period may be added to just one input. -/
theorem shiftSum {P : ℕ → Prop} {k n u : ℕ} (pos : 0 < k)
    (s : SumOf P k n) (h : ∀ i, P i → P (i+u)) : SumOf P k (n+u) := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨i,j,rfl,p,q⟩ := s
    exact ⟨i+u,j,by omega,h i p,q⟩

/-- A finite initial segment of any sequence has a strict upper bound. -/
theorem segmentBound (F : ℕ → ℕ) (n : ℕ) : ∃ v, ∀ i, i ≤ n → F i < v := by
  induction n with
  | zero => exact ⟨F 0+1,fun i hi => by rw [show i = 0 by omega]; omega⟩
  | succ n ih =>
    obtain ⟨v,h⟩ := ih
    refine ⟨v+F (n+1)+1,fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le hi with rfl | p
    · omega
    · have := h i (by omega); omega

namespace Game
variable (g : Game)
def Force (F : ℕ → ℕ) (x v : ℕ) := g.Hit (fun y => F y = v) x

/-- The mex law of Definition 2.2(ii), also on terminal heaps. -/
structure IsF (F : ℕ → ℕ) : Prop where
  missing : ∀ x, ¬g.Force F x (F x)
  lower : ∀ x v, v < F x → g.Force F x v

/-- Every split uses a nonempty list of strictly smaller heaps. -/
theorem below {P : ℕ → Prop} {x : ℕ} (h : g.Hit P x) : ∃ i, i < x ∧ P i := by
  obtain ⟨k,c,n,r,f,q⟩ := h
  have := g.valid _ _ r
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨y,z,rfl,p,_⟩ := q
    exact ⟨y,by omega,p⟩

/-- Pointwise equality below the parent suffices for forceability. -/
theorem forceCongr {x v : ℕ} {F G : ℕ → ℕ}
    (eq : ∀ i, i < x → F i = G i) (h : g.Force F x v) : g.Force G x v := by
  obtain ⟨k,c,n,r,f,q⟩ := h
  have := g.valid _ _ r
  exact ⟨k,c,n,r,f,monoSum q fun i hi p => (eq i (by omega)).symm.trans p⟩

/-- The forceable set always omits some value. -/
theorem absent (F : ℕ → ℕ) (x : ℕ) : ∃ v, ¬g.Force F x v := by
  obtain ⟨v,h⟩ := segmentBound F x
  refine ⟨v,fun h' => ?_⟩
  obtain ⟨i,j,k⟩ := g.below h'
  have := h i (by omega)
  omega

open Classical in
noncomputable def mover (g : Game) (x : ℕ) : ℕ :=
  Nat.find (g.absent (fun i => if _ : i < x then g.mover i else 0) x)
termination_by x

/-- The mover-splits recurrence has a solution. -/
theorem moverLaw : g.IsF g.mover := by
  classical
  constructor
  · intro x p
    rw [mover] at p
    let f := fun i => if i < x then g.mover i else 0
    exact (Nat.find_spec (g.absent f x))
      (g.forceCongr (F:=g.mover) (G:=f) (by intro i hi; simp [f,hi]) p)
  · intro x v hv
    rw [mover] at hv
    let f := fun i => if i < x then g.mover i else 0
    apply g.forceCongr (F:=f) (by intro i hi; simp [f,hi])
    exact Classical.byContradiction fun q => (Nat.not_lt_of_ge
      (Nat.find_min' (g.absent f x) q)) hv

variable {g} {F : ℕ → ℕ}

/-- Local mex agreement through any prefix implies global agreement on that prefix. -/
theorem prefixMex (N : ℕ)
    (miss : ∀ x, x < N → ¬g.Force F x (F x))
    (low : ∀ x, x < N → ∀ v, v < F x → g.Force F x v) :
    ∀ x, x < N → g.mover x = F x := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    have eq : ∀ i, i < x → g.mover i = F i := fun i hi => ih i hi (by omega)
    rcases Nat.lt_trichotomy (g.mover x) (F x) with p|p|p
    · exact False.elim (g.moverLaw.missing x
        (g.forceCongr (fun i hi => (eq i hi).symm) (low x hx _ p)))
    · exact p
    · exact False.elim (miss x hx (g.forceCongr eq (g.moverLaw.lower x _ p)))

/-- The functions satisfying the two clauses of mex are precisely the canonical solution. -/
theorem moverUnique : g.IsF F ↔ g.mover = F := by
  constructor
  · intro h
    funext x
    exact prefixMex (x+1) (fun y _ => h.missing y) (fun y _ => h.lower y) x (by omega)
  · rintro rfl; exact g.moverLaw

/-- Terminal heaps and the first active heap determine the least cost. -/
theorem firstActive (e : g.IsF F) : (∀ x, x < g.s → F x = 0) ∧ F g.s ≠ 0 := by
  have term : ∀ x, x < g.s → F x = 0 := by
    intro x hx
    by_contra h
    obtain ⟨k,c,n,r,eq,_⟩ := e.lower x 0 (by omega)
    have := g.valid _ _ r
    omega
  refine ⟨term,fun hs => e.missing g.s ?_⟩
  rw [hs]
  have := g.basic
  exact ⟨_,_,0,g.least,by omega,pad (P:=fun i => F i = 0) (term 0 (by omega))
    (term 0 (by omega)) (by omega)⟩
end Game
end Audit
