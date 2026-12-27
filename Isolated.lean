import Recovery

/-! The two holes next to the first isolated point, S Proposition 3.2. -/
namespace Squares.Grid
open Audit Audit.Greedy
variable (g : Grid) {K : ℕ → Prop} {t n : ℕ}

/-- Every excluded position at most p+1 uses only members of I.
    Each summand has at least a stones left for the other terms. -/
theorem early (valid : ∀ k, K k → 2 ≤ k) (law : Law K g.a g.Accept)
    (l : g.a ≤ n) (h : n ≤ g.p+1) (no : ¬g.Accept n) :
    ∃ k, K k ∧ k*g.a ≤ n ∧ n ≤ k*(2*g.a-1) := by
  have bd := g.ordered
  have miss : Excluded K g.Accept n := by
    by_contra u; exact no ((law _).mpr ⟨l,u⟩)
  obtain ⟨k,v,s⟩ := miss
  have vk := valid _ v
  have ini (y : ℕ) (a : y+g.a ≤ n) (b : g.Accept y) : Initial g.a y := by
    rw [g.firstRow (by omega)] at b
    unfold RowZero Block Initial at b
    unfold Initial; omega
  refine ⟨k,v,?_⟩
  have si : SumOf (Initial g.a) k n := by
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨x,z,rfl,u,w⟩ := s
      have low : g.a ≤ x := u.1
      have := sumBounds (l:=g.a) (u:=z) w (fun _ a b => ⟨b.1,a⟩)
      have r := Nat.mul_le_mul_right g.a (show 1 ≤ k by omega)
      rw [Nat.one_mul] at r
      exact ⟨x,z,rfl,ini x (by omega) u,monoSum w fun y yu => ini y (by omega)⟩
  exact sumBounds si (fun _ _ b => b)

/-- The holes p−1 and p+1 are respectively a right and a left endpoint. -/
theorem neighbors (valid : ∀ k, K k → 2 ≤ k) (law : Law K g.a g.Accept) :
    ∃ k j, K k ∧ K j ∧ g.p = k*(2*g.a-1)+1 ∧ g.p+1 = j*g.a := by
  have bd := g.ordered
  have row (n : ℕ) (h : n < g.a+g.m) := g.firstRow h
  unfold RowZero Block Initial at row
  have ok : g.Accept g.p := by rw [row _ (by omega)]; omega
  have I (n : ℕ) (l : g.a ≤ n) (u : n ≤ 2*g.a-1) : g.Accept n := by
    rw [row _ (by omega)]; omega
  have avoid (k : ℕ) (v : K k) (l : k*g.a ≤ g.p) (u : g.p ≤ k*(2*g.a-1)) : False :=
    ((law _).mp ok).2 ⟨k,v,interval I k g.p l u⟩
  obtain ⟨k,hk,kl,ku⟩ := g.early (n:=g.p-1) valid law (by omega) (by omega)
    (by rw [row _ (by omega)]; omega)
  obtain ⟨j,hj,jl,ju⟩ := g.early (n:=g.p+1) valid law (by omega) (by omega)
    (by rw [row _ (by omega)]; omega)
  exact ⟨k,j,hk,hj,by by_contra z; exact avoid k hk (by omega) (by omega),
    by by_contra z; exact avoid j hj (by omega) (by omega)⟩

/-- If 3 is allowed, the right endpoint has length at least a+2,
    so the opposite length is at least 2a+3. -/
theorem threeBound (valid : ∀ k, K k → 2 ≤ k) (law : Law K g.a g.Accept)
    (cap : ∀ k, K k → k ≤ t) (three : K 3) : g.a ≤ (t-3)/2 := by
  obtain ⟨k,j,hk,hj,p,q⟩ := g.neighbors valid law
  have bd := g.ordered
  have k3 : 3 ≤ k := by
    by_contra s
    rw [show k = 2 by have := valid _ hk; omega] at p
    have ok : g.Accept g.p := by
      rw [g.firstRow (by omega)]; exact .inl (.inr rfl)
    apply ((law _).mp ok).2
    refine ⟨3,three,interval (l:=g.a) (u:=2*g.a-1) ?_ 3 g.p (by omega) (by omega)⟩
    intro n l u
    rw [g.firstRow (by omega)]; exact .inl (.inl ⟨l,u⟩)
  have twice : k*(2*g.a-1)+k = 2*(k*g.a) := by
    calc
      _ = k*((2*g.a-1)+1) := by rw [Nat.mul_add,Nat.mul_one]
      _ = _ := by rw [show 2*g.a-1+1 = 2*g.a by omega]; ring
  have less : j < 2*k := by
    apply lt_of_mul_lt_mul_right _ (by omega : 0 ≤ g.a)
    rw [Nat.mul_assoc]; omega
  have u := Nat.mul_le_mul_right g.a (show j+1 ≤ 2*k by omega)
  rw [Nat.succ_mul,Nat.mul_assoc] at u
  have v := Nat.mul_le_mul_right (2*g.a-1) (show g.a+2 ≤ k by omega)
  have lim : (2*g.a+3)*g.a = (g.a+2)*(2*g.a-1)+2 := by
    have h := Nat.sub_add_cancel (show 1 ≤ 2*g.a by omega)
    have f := congrArg (fun x => (g.a+2)*x) h
    dsimp only at f
    linarith only [f]
  have := le_of_mul_le_mul_right (show (2*g.a+3)*g.a ≤ j*g.a by omega) (by omega : 0 < g.a)
  have := cap j hj
  omega

/-- Without length 3 the first isolated point is 4a−1 and 4 is compulsory. -/
theorem noThree (valid : ∀ k, K k → 2 ≤ k) (law : Law K g.a g.Accept)
    (three : ¬K 3) : g.p = 4*g.a-1 ∧ K 4 := by
  obtain ⟨k,j,hk,hj,p,q⟩ := g.neighbors valid law
  have bd := g.ordered
  have lo := Nat.mul_le_mul_right (2*g.a-1) (valid k hk)
  have eq : g.p = 4*g.a-1 := by
    by_contra bad
    obtain ⟨r,hr,rl,ru⟩ := g.early (n:=4*g.a-1) valid law (by omega) (by omega) (by
      rw [g.firstRow (by omega)]; unfold RowZero Block Initial; omega)
    have h := valid r hr
    have b := le_of_mul_le_mul_right (show r*g.a ≤ 4*g.a by omega) (by omega : 0 < g.a)
    have ne : r ≠ 4 := by rintro rfl; omega
    have := show r ≠ 3 from fun w => three (w ▸ hr)
    rw [show r = 2 by omega] at ru; omega
  have j4 : j = 4 := mul_right_cancel₀ (by omega : g.a ≠ 0) (by omega : j*g.a = 4*g.a)
  exact ⟨eq,j4 ▸ hj⟩

end Squares.Grid
