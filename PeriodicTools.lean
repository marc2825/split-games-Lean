import Periodic

/-! Two consequences of the periodic criterion and greedy recursion,
used to relate the shorter tests in the earlier draft to Section 2. -/
namespace Audit.Greedy
variable {K J U R : ℕ → Prop} {a p k y t : ℕ}

/-- Replace every summand by its representative in the first period.
Their total is congruent to the old sum and bounded by k(a+p-1). -/
theorem firstRepresentatives (hp : 0 < p) (w : SumOf (Periodic a p R) k y) :
    ∃ z, SumOf (Periodic a p R) k z ∧ z%p = y%p ∧ z ≤ k*(a+p-1) := by
  induction k generalizing y with
  | zero =>
    change y = 0 at w
    exact ⟨0,rfl,by rw [w],by simp⟩
  | succ k ih =>
    obtain ⟨x,n,rfl,h,s⟩ := w
    obtain ⟨z,b,e,l⟩ := ih s
    let r := a+(x-a)%p
    have low : a ≤ r := Nat.le_add_right _ _
    have top : r < a+p := Nat.add_lt_add_left (Nat.mod_lt _ hp) _
    have eq : r%p = x%p := by
      unfold r
      rw [Nat.add_mod_mod,Nat.add_sub_of_le h.1]
    refine ⟨r+z,⟨r,z,rfl,⟨low,by rw [eq]; exact h.2⟩,b⟩,?_,?_⟩
    · rw [Nat.add_mod,eq,e,← Nat.add_mod]
    rw [Nat.succ_mul]
    omega

/-- Agreement through the inclusive endpoint t(a+p-1) certifies the
entire periodic model, for arbitrary residue sets. -/
theorem finiteWindow (ha : 1 ≤ a) (hp : 0 < p) (ht : 2 ≤ t)
    (bounds : ∀ i, K i → 2 ≤ i ∧ i ≤ t)
    (h : ∀ n, a ≤ n → n ≤ t*(a+p-1) → (W K a n ↔ Periodic a p R n)) :
    W K a = Periodic a p R := by
  have valid : ∀ i, K i → 2 ≤ i := fun _ v => (bounds _ v).1
  have law := canonical ha valid
  refine (periodicCriterion ha hp valid).mpr ⟨?_,?_⟩
  · intro j v col
    obtain ⟨lo,hi⟩ := bounds _ v
    obtain ⟨x,acc,s⟩ := liftPeriod hp (show 1 ≤ j by omega) col a
    obtain ⟨z,u,e,m⟩ := firstRepresentatives hp s
    have lim := Nat.mul_le_mul_right (a+p-1) hi
    have zmin := sumBounds (l:=a) (u:=z) u (fun _ w r => ⟨r.1,w⟩)
    have := Nat.mul_le_mul_right a lo
    have hz : W K a z := (h z (by omega) (by omega)).mpr
      ⟨by omega,by rw [e]; exact acc.2⟩
    exact ((law z).mp hz).2 ⟨j,v,monoSum u
      (fun i le p => (h i p.1 (by omega)).mpr p)⟩
  intro n l r no
  have := Nat.mul_le_mul_right (a+p-1) ht
  have cap : n ≤ t*(a+p-1) := by omega
  have reject := mt (h n l cap).mp no
  by_contra miss
  apply reject
  refine (law n).mpr ⟨l,?_⟩
  rintro ⟨i,v,s⟩
  exact miss ⟨i,v,monoSum s (fun j le w =>
    (h j ((law j).mp w).1 (by omega)).mp w)⟩

/-- Sandwich principle. A single included rule set supplies coverage.
For each permitted length any rule set giving the same U supplies
noncollision. The collection need not have an enumeration. -/
theorem sandwich (ha : 1 ≤ a) (valid : ∀ i, K i → 2 ≤ i)
    (sub : ∀ i, J i → K i) (base : W J a = U)
    (each : ∀ i, K i → ∃ L : ℕ → Prop, L i ∧ (∀ j, L j → 2 ≤ j) ∧ W L a = U) :
    W K a = U := by
  have law := canonical ha (fun i w => valid i (sub i w))
  rw [base] at law
  apply unique ha valid
  intro n
  constructor
  · intro u
    refine ⟨((law n).mp u).1,?_⟩
    rintro ⟨i,v,s⟩
    obtain ⟨L,e,b,r⟩ := each i v
    have w := canonical ha b
    rw [r] at w
    exact ((w n).mp u).2 ⟨i,e,s⟩
  rintro ⟨l,no⟩
  refine (law n).mpr ⟨l,?_⟩
  rintro ⟨i,v,s⟩
  exact no ⟨i,sub _ v,s⟩

end Audit.Greedy
