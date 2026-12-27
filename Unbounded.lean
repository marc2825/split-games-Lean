import Mover

/-! Proposition 7.4, with an elementary infinite pigeonhole argument.
    The finite palette is arbitrary and no digital formula is used. -/
namespace Audit.Palette

def Often (S : ℕ → Prop) := ∀ n, ∃ i, n < i ∧ S i

/-- One color occurs arbitrarily far out in any unbounded set. -/
theorem pigeon {S : ℕ → Prop} (inf : Often S) (f : ℕ → ℕ) (B : ℕ)
    (bd : ∀ i, S i → f i ≤ B) : ∃ c, c ≤ B ∧ Often (fun i => S i ∧ f i = c) := by
  induction B generalizing S with
  | zero =>
    refine ⟨0,by omega,fun n => ?_⟩
    obtain ⟨i,l,w⟩ := inf n
    exact ⟨i,l,w,by have := bd _ w; omega⟩
  | succ B ih =>
    by_cases last : Often (fun i => S i ∧ f i = B+1)
    · exact ⟨_,le_rfl,last⟩
    unfold Often at last
    obtain ⟨n,none⟩ := not_forall.mp last
    have tail : Often (fun i => S i ∧ n < i) := by
      intro m
      obtain ⟨i,l,w⟩ := inf (n+m)
      exact ⟨i,by omega,w,by omega⟩
    obtain ⟨c,u,h⟩ := ih tail (by
      rintro i ⟨w,l⟩
      have ne : f i ≠ B+1 := fun e => none ⟨i,l,w,e⟩
      have := bd i w; omega)
    refine ⟨c,by omega,fun m => ?_⟩
    obtain ⟨i,l,⟨w,_⟩,v⟩ := h m
    exact ⟨i,l,w,v⟩

/-- A sequence of vertices whose edge color depends only on the earlier vertex. -/
theorem stabilize (f : ℕ → ℕ) (B : ℕ) (bd : ∀ i, f i ≤ B) :
    ∃ v c : ℕ → ℕ, (∀ i, c i ≤ B) ∧
      ∀ i j, i < j → v i < v j ∧ f (v j-v i) = c i := by
  classical
  let R := {S : ℕ → Prop // Often S}
  have step : ∀ s : R, ∃ x d, ∃ t : R, s.val x ∧ d ≤ B ∧
      ∀ y, t.val y → s.val y ∧ x < y ∧ f (y-x) = d := by
    intro s
    obtain ⟨x,_,w⟩ := s.property 0
    have tail : Often (fun y => s.val y ∧ x < y) := by
      intro n
      obtain ⟨i,l,u⟩ := s.property (x+n)
      exact ⟨i,by omega,u,by omega⟩
    obtain ⟨d,u,t⟩ := pigeon tail (fun y => f (y-x)) B (fun i _ => bd _)
    exact ⟨x,d,⟨_,t⟩,w,u,fun y h => ⟨h.1.1,h.1.2,h.2⟩⟩
  choose x d next spec using step
  let start : R := ⟨fun _ => True,fun n => ⟨n+1,by omega,trivial⟩⟩
  let path : ℕ → R := Nat.rec start (fun _ s => next s)
  have back : ∀ i j, i ≤ j → ∀ y, (path j).val y → (path i).val y := by
    intro i j le
    induction le with
    | refl => exact fun _ h => h
    | step le ih => exact fun y h => ih y ((spec _).2.2 y h).1
  refine ⟨fun i => x (path i),fun i => d (path i),fun i => (spec _).2.1,?_⟩
  intro i j h
  exact ((spec (path i)).2.2 _ (back (i+1) j h _ (spec (path j)).1)).2

/-- Consecutive gaps of k edges and their sum have the same color.
    The sum accounting is already in slack coordinates. -/
theorem gaps (F : ℕ → ℕ) (u B : ℕ) (bd : ∀ i, F i ≤ B) (k : ℕ) (hk : 1 ≤ k) :
    ∃ v y, SumOf (fun i => F i = v) k y ∧ F ((k-1)*u+y) = v := by
  obtain ⟨x,c,bound,edge⟩ := stabilize (fun n => F ((n-1)*u)) B (fun _ => bd _)
  obtain ⟨v,_,inf⟩ := pigeon (S:=fun _ => True) (fun n => ⟨n+1,by omega,trivial⟩)
    c B (fun i _ => bound i)
  obtain ⟨a,_,_,ca⟩ := inf 0
  have path : ∀ l : ℕ, ∃ j y, a ≤ j ∧ (0 < l → a < j) ∧ c j = v ∧
      SumOf (fun i => F i = v) l y ∧ (x j-x a)*u = l*u+y := by
    intro l
    induction l with
    | zero => exact ⟨a,0,le_rfl,by omega,ca,rfl,by simp⟩
    | succ l ih =>
      obtain ⟨j,y,aj,_,cj,w,id⟩ := ih
      obtain ⟨m,jm,_,cm⟩ := inf j
      obtain ⟨lt,col⟩ := edge j m jm
      have le : x a ≤ x j := by
        rcases Nat.eq_or_lt_of_le aj with e|e
        · rw [e]
        · exact Nat.le_of_lt (edge _ _ e).1
      refine ⟨m,_,by omega,by omega,cm,⟨_,y,rfl,col.trans cj,w⟩,?_⟩
      rw [show x m-x a = (x j-x a)+(x m-x j-1)+1 by omega,
        Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.succ_mul,id]
      omega
  obtain ⟨j,y,_,aj,_,w,id⟩ := path k
  obtain ⟨lt,col⟩ := edge a j (aj hk)
  have e : (x j-x a-1)*u = (k-1)*u+y := by
    have mul (n : ℕ) (l : 1 ≤ n) : (n-1)*u+u = n*u := by
      rw [← Nat.succ_mul,show (n-1).succ = n by omega]
    have := mul (x j-x a) (by omega)
    have := mul k hk
    omega
  exact ⟨v,y,w,by rw [← e]; exact col.trans ca⟩

end Audit.Palette

namespace Audit.Game

/-- Proposition 7.4. A rule of cost divisible by arity minus one
    excludes every global upper bound on the mover values. -/
theorem unbounded {g : Game} {k c : ℕ} (r : g.rule k c) (div : k-1 ∣ c) :
    ∀ B, ∃ x, B < g.mover x := by
  intro B
  by_contra none
  have bd : ∀ i, g.mover i ≤ B := fun i => Nat.le_of_not_gt (fun t => none ⟨i,t⟩)
  obtain ⟨u,rfl⟩ := div
  have := g.valid _ _ r
  obtain ⟨v,y,w,e⟩ := Palette.gaps g.mover u B bd k (by omega)
  apply g.moverLaw.missing ((k-1)*u+y)
  rw [e]
  exact ⟨k,_,y,r,rfl,w⟩

end Audit.Game
