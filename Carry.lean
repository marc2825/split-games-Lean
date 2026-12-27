import DigitSumsets

/-! Splits with a prescribed carry (Lemma 5.2(i)). The witness records the
    quotients of the very same heaps that witness the colors. -/
namespace Audit.Digit
variable {b s q k c p h j x n : ℕ}

/-- The proposed value at a heap, with a zero prefix in each block. -/
noncomputable def color (b s q x : ℕ) :=
  if x % q < s then 0 else run b (x / q) + 1

/-- The interval J of totals obtainable using positive remainders. -/
def J (s q k c x : ℕ) := k*s+c ≤ x ∧ x ≤ k*(q-1)+c

/-- A carry is a nonempty intersection of J with the positive block B_p. -/
def Carry (s q k c p : ℕ) := ∃ r, s ≤ r ∧ r < q ∧ J s q k c (p*q+r)

/-- A list of k heaps of the specified positive color, with sum n and
    block-index sum j. The two sums use a single list. -/
def Parts (b s q h : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, n, j => n = 0 ∧ j = 0
  | k+1, n, j => ∃ y z i, color b s q y = h+1 ∧ n = y+z ∧
      j = y/q+i ∧ Parts b s q h k z i

/-- Actual split at cost c with parent and children of color h+1. -/
def SameSplit (b s q k c p h : ℕ) :=
  ∃ x n j, x = c+n ∧ color b s q x = h+1 ∧ x/q = j+p ∧ Parts b s q h k n j

/-- Equation (5.3) written without signed subtraction: d ≡ y+p,
    where d belongs to D_h and y belongs to kD_h. -/
def Clash (b k p h : ℕ) :=
  ∃ y, SumOf (D b h) k y ∧ D b h ((y+p) % b^(h+1))

/-- A carry is safe if no height admits a collision. -/
def Safe (b k p : ℕ) := ∀ h, ¬Clash b k p h

/-- Each positive color determines both a remainder test and an index test. -/
theorem colorPos : color b s q x = h+1 ↔ s ≤ x%q ∧ run b (x/q) = h := by
  unfold color
  split <;> omega

/-- Division and remainder recover the index and position in a positive block. -/
theorem block {r : ℕ} (hr : r < q) (j : ℕ) :
    (j*q+r)/q = j ∧ (j*q+r)%q = r := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.add_zero]
  exact ⟨rfl,rfl⟩

/-- Erasing the index accounting recovers exactly the original sum predicate. -/
theorem partsExist : SumOf (fun y => color b s q y = h+1) k n ↔
    ∃ j, Parts b s q h k n j := by
  induction k generalizing n with
  | zero => simp [Parts,SumOf]
  | succ k ih =>
    constructor
    · rintro ⟨y,z,rfl,hy,hz⟩
      obtain ⟨i,hi⟩ := ih.mp hz
      exact ⟨_,y,z,i,hy,rfl,rfl,hi⟩
    · rintro ⟨_,y,z,i,hy,rfl,rfl,hi⟩
      exact ⟨y,z,rfl,hy,ih.mpr ⟨i,hi⟩⟩

/-- Separate the block indices from the positive remainders. -/
theorem partsBounds (hq : 0 < q) (hp : Parts b s q h k n j) :
    SumOf (fun i => run b i = h) k j ∧
      j*q+k*s ≤ n ∧ n ≤ j*q+k*(q-1) := by
  induction k generalizing n j with
  | zero => simp [Parts] at hp; simp [hp.1,hp.2,SumOf]
  | succ k ih =>
    obtain ⟨y,z,i,hy,rfl,rfl,hi⟩ := hp
    obtain ⟨a,d⟩ := colorPos.mp hy
    obtain ⟨w,l,u⟩ := ih hi
    refine ⟨⟨_,_,rfl,d,w⟩,?_⟩
    have e := Nat.div_add_mod y q
    rw [Nat.mul_comm] at e
    have := Nat.mod_lt y hq
    rw [Nat.add_mul,Nat.succ_mul,Nat.succ_mul]
    omega

/-- Independent sums of indices and positive remainders give actual heaps. -/
theorem assemble {v : ℕ} (hj : SumOf (fun i => run b i = h) k j)
    (hv : SumOf (fun r => s ≤ r ∧ r < q) k v) :
    Parts b s q h k (j*q+v) j := by
  induction k generalizing j v with
  | zero => simp [SumOf] at hj hv; simp [Parts,hj,hv]
  | succ k ih =>
    obtain ⟨i,j,rfl,hi,hj⟩ := hj
    obtain ⟨r,v,rfl,⟨lr,ur⟩,hv⟩ := hv
    obtain ⟨d,m⟩ := block ur i
    refine ⟨i*q+r,j*q+v,j,colorPos.mpr ?_,by ring,by rw [d],ih hj hv⟩
    rw [m,d]
    exact ⟨lr,hi⟩

/-- Every positive-parent split determines a carry and a sum of block indices. -/
theorem extractCarry {r : ℕ} (ur : r < q)
    (hsum : SumOf (fun i => color b s q i = h+1) k n) (eq : j*q+r = c+n) :
    ∃ i p, SumOf (fun a => run b a = h) k i ∧ j = i+p ∧ J s q k c (p*q+r) := by
  obtain ⟨i,hi⟩ := partsExist.mp hsum
  obtain ⟨w,l,u⟩ := partsBounds (by omega) hi
  have ij : i ≤ j := by
    by_contra hn
    have := Nat.mul_le_mul_right q (show j+1 ≤ i by omega)
    rw [Nat.succ_mul] at this
    omega
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le ij
  rw [Nat.add_mul] at eq
  exact ⟨i,p,w,rfl,by unfold J; omega⟩

/-- Each covered positive position can be realized with any admissible index sum. -/
theorem realize {r : ℕ} (ur : r < q) (cover : J s q k c (p*q+r))
    (hj : SumOf (fun i => run b i = h) k j) :
    ∃ n, (j+p)*q+r = c+n ∧ Parts b s q h k n j := by
  obtain ⟨l,u⟩ := cover
  have w := interval (P:=fun a => s ≤ a ∧ a < q) (l:=s) (u:=q-1)
    (fun _ lo hi => ⟨lo,by omega⟩) k (p*q+r-c) (by omega) (by omega)
  exact ⟨_,by rw [Nat.add_mul]; omega,assemble hj w⟩

/-- Reducing the summands leaves the sum unchanged modulo the digit period. -/
theorem reduceRun (hb : 2 ≤ b) (hj : SumOf (fun i => run b i = h) k j) :
    ∃ y, SumOf (D b h) k y ∧ y % b^(h+1) = j % b^(h+1) := by
  induction k generalizing j with
  | zero => simp [SumOf] at hj; exact ⟨0,rfl,by rw [hj]⟩
  | succ k ih =>
    obtain ⟨i,j,rfl,hi,hj⟩ := hj
    obtain ⟨y,hy,e⟩ := ih hj
    refine ⟨_,⟨_,_,rfl,(runEq hb).mp hi,hy⟩,?_⟩
    rw [Nat.mod_add_mod,Nat.add_mod i y,e,← Nat.add_mod]

/-- A digit word already represents an index of exact run length h. -/
theorem wordRun (hb : 2 ≤ b) (d : D b h x) : run b x = h := by
  have lt := Nat.lt_of_lt_of_le d.1 (Nat.pow_le_pow_right (by omega) (Nat.le_succ h))
  rw [runEq hb,Nat.mod_eq_of_lt lt]
  exact d

/-- Lemma 5.2(i). No assumption on the zero blocks is needed. -/
theorem splitIffClash (hb : 2 ≤ b) (hp : Carry s q k c p) :
    SameSplit b s q k c p h ↔ Clash b k p h := by
  obtain ⟨r,lr,ur,cover⟩ := hp
  constructor
  · rintro ⟨x,n,j,_,hx,e,parts⟩
    obtain ⟨y,hy,eq⟩ := reduceRun hb (partsBounds (by omega) parts).1
    refine ⟨y,hy,?_⟩
    rw [Nat.add_mod_eq_add_mod_right p eq,← e]
    exact (runEq hb).mp (colorPos.mp hx).2
  · rintro ⟨y,hy,hd⟩
    obtain ⟨n,e,w⟩ := realize (h:=h) (b:=b) ur cover
      (monoSum hy fun _ _ => wordRun hb)
    obtain ⟨a,d⟩ := block ur (y+p)
    refine ⟨_,n,y,e,colorPos.mpr ?_,a,w⟩
    rw [a,d]
    exact ⟨lr,(runEq hb).mpr hd⟩

end Audit.Digit
