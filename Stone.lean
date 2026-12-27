import Greedy

/-! G, Corollary 3.2. Transport the entire greedy support and the
    exceptional set from nonnegative slack to positive stone coordinates. -/
namespace Audit.Greedy
variable {g : Game} {K : ℕ → Prop} {a m k c n : ℕ}

/-- No discards: removing m stones per part turns c into (k−1)m.
    The equation c+m = km avoids truncated subtraction. -/
def NoDiscards (g : Game) (K : ℕ → Prop) (m a : ℕ) :=
  g.A+m = a ∧ ∀ k c, g.rule k c ↔ K k ∧ c+m = k*m

/-- Every allowed arity gives its physical rule. -/
theorem stoneRule (r : NoDiscards g K m a) (valid : ∀ k, K k → 2 ≤ k) (w : K k) :
    g.rule k ((k-1)*m) := by
  have := valid k w
  exact (r.2 _ _).mpr ⟨w,by rw [← Nat.succ_mul,show (k-1).succ = k by omega]⟩

/-- The minimum-cost arity is the least allowed arity, and a ≥ dm. -/
theorem stoneLeast (hm : 1 ≤ m) (r : NoDiscards g K m a)
    (valid : ∀ k, K k → 2 ≤ k) :
    K g.d ∧ g.d*m ≤ a ∧ g.d-1 ≤ g.s ∧ ∀ k, K k → g.d ≤ k := by
  obtain ⟨w,e⟩ := (r.2 _ _).mp g.least
  have s := g.basic
  have z := r.1
  have bound := Nat.mul_le_mul_left (g.d-1) hm
  rw [Nat.mul_one] at bound
  have h : (g.d-1)*m+m = g.d*m := by
    rw [← Nat.succ_mul,show (g.d-1).succ = g.d by omega]
  refine ⟨w,by omega,by omega,?_⟩
  intro k u
  have cost := stoneRule r valid u
  have := g.valid _ _ cost
  have := ((r.2 _ _).mp cost).2
  exact Nat.le_of_mul_le_mul_right (by omega : g.d*m ≤ k*m) hm

/-- Translating a greedy split gives exactly a sum of allowed stone heaps. -/
theorem stoneHit (r : NoDiscards g K m a) (valid : ∀ k, K k → 2 ≤ k)
    (U : ℕ → Prop) (x : ℕ) :
    Excluded K (Shift m U) (x+m) ↔ g.Hit U x := by
  constructor
  · rintro ⟨k,w,t⟩
    obtain ⟨y,sy,e⟩ := shiftIff.mp t
    have u := stoneRule r valid w
    have := ((r.2 _ _).mp u).2
    exact ⟨k,_,y,u,by omega,sy⟩
  · rintro ⟨k,c,y,u,e,sy⟩
    obtain ⟨w,v⟩ := (r.2 _ _).mp u
    exact ⟨k,w,shiftIff.mpr ⟨y,sy,by omega⟩⟩

/-- In stone coordinates the support is the ordinary greedy K-sum-free set. -/
theorem stoneSupport (hm : 1 ≤ m) (r : NoDiscards g K m a)
    (valid : ∀ k, K k → 2 ≤ k) :
    W K a = Shift m (fun x => g.value x ≠ 0) := by
  have z := r.1
  apply unique (by omega) valid
  intro y
  constructor
  · rintro ⟨x,h,rfl⟩
    obtain ⟨l,u⟩ := (Game.support g.canonical x).mp h
    exact ⟨by omega,fun t => u ((stoneHit r valid _ x).mp t)⟩
  · rintro ⟨l,u⟩
    refine ⟨y-m,(Game.support g.canonical _).mpr ⟨by omega,?_⟩,by omega⟩
    rw [← stoneHit r valid,Nat.sub_add_cancel (by omega : m ≤ y)]
    exact u

/-- The upper cutoff D translates to da. -/
theorem stoneTop (hm : 1 ≤ m) (r : NoDiscards g K m a)
    (valid : ∀ k, K k → 2 ≤ k) : g.D+m = g.d*a := by
  obtain ⟨k,c,w,e⟩ := g.attains
  obtain ⟨u,d⟩ := (r.2 _ _).mp w
  have low := Nat.mul_le_mul_right a ((stoneLeast hm r valid).2.2.2 _ u)
  have hi := (g.valid _ _ g.least).2.2.2
  have q := ((r.2 _ _).mp g.least).2
  rw [← r.1,Nat.mul_add,Nat.mul_add k] at low
  rw [← r.1,Nat.mul_add]
  omega

/-- Terminal intervals become [km,k(a−1)] after translation. -/
theorem stoneInterval (r : NoDiscards g K m a) (u : g.rule k c) :
    c+k*(g.A-1)+m = k*(a-1) := by
  have := g.basic
  have := ((r.2 _ _).mp u).2
  rw [show a-1 = g.A-1+m by have := r.1; omega,Nat.mul_add]
  omega

/-- The next allowed arity is optional. None encodes the singleton case. -/
def Next (K : ℕ → Prop) (d : ℕ) : Option ℕ → Prop
  | none => ∀ k, K k → k ≤ d
  | some e => K e ∧ d < e ∧ ∀ k, K k → d < k → e ≤ k

/-- The right endpoint em is omitted altogether if there is no second arity. -/
def Before (m n : ℕ) : Option ℕ → Prop
  | none => True
  | some e => n < e*m

/-- A single bound involving e is equivalent to all higher-arity cutoffs. -/
theorem nextCut {e : Option ℕ} {d : ℕ} (h : Next K d e) :
    Before m n e ↔ ∀ k, K k → d < k → n < k*m := by
  cases e with
  | none =>
    exact ⟨fun _ k w t => False.elim (Nat.not_lt_of_ge (h k w) t),fun _ => trivial⟩
  | some e =>
    obtain ⟨w,u,z⟩ := h
    exact ⟨fun l k v t => Nat.lt_of_lt_of_le l (Nat.mul_le_mul_right m (z k v t)),
      fun l => l e w u⟩

/-- Removing the terminal intervals leaves exactly the exceptional interval. -/
theorem stoneException (hm : 1 ≤ m) (r : NoDiscards g K m a)
    (valid : ∀ k, K k → 2 ≤ k) {e : Option ℕ} (next : Next K g.d e) (hn : m ≤ n) :
    g.T (n-m) ↔ g.d*(a-1)+1 ≤ n ∧ n < g.d*a ∧ a ≤ n ∧ Before m n e := by
  obtain ⟨_,lo,_,least⟩ := stoneLeast hm r valid
  have z := r.1
  have t := stoneTop hm r valid
  have dm := ((r.2 _ _).mp g.least).2
  have endD := stoneInterval r g.least
  have da : g.d ≤ a := by
    have h := Nat.mul_le_mul_left g.d hm
    rw [Nat.mul_one] at h; omega
  rw [nextCut next]
  constructor
  · rintro ⟨l,u,no⟩
    have first : g.d*(a-1) < n := by
      by_contra hn'
      exact no ⟨_,_,g.least,by omega,by omega⟩
    refine ⟨first,by omega,by omega,?_⟩
    intro k w above
    by_contra bad
    have rule := stoneRule r valid w
    have eq := ((r.2 _ _).mp rule).2
    have endK := stoneInterval r rule
    have grow := Nat.mul_le_mul_right (a-1) (show g.d+1 ≤ k from above)
    rw [Nat.succ_mul] at grow
    have id : g.d*(a-1)+g.d = g.d*a := by
      rw [← Nat.mul_succ,show (a-1).succ = a by omega]
    exact no ⟨_,_,rule,by omega,by omega⟩
  · rintro ⟨first,u,l,all⟩
    refine ⟨by omega,by omega,?_⟩
    rintro ⟨k,c,w,cm,hi⟩
    obtain ⟨v,h⟩ := (r.2 _ _).mp w
    have endK := stoneInterval r w
    rcases Nat.eq_or_lt_of_le (least k v) with eq|lt
    · rw [← eq] at endK hi; omega
    · have := all k v lt; omega

open Classical in
/-- Corollary 3.2, including a singleton set of arities and an empty exception interval. -/
theorem physicalStones (hm : 1 ≤ m) (r : NoDiscards g K m a)
    (valid : ∀ k, K k → 2 ≤ k) {e : Option ℕ} (next : Next K g.d e) (hn : m ≤ n) :
    g.value (n-m) = (if W K a n then 1 else 0) +
      (if g.d*(a-1)+1 ≤ n ∧ n < g.d*a ∧ a ≤ n ∧ Before m n e then 1 else 0) := by
  have pos : W K a n ↔ g.value (n-m) ≠ 0 := by
    rw [stoneSupport hm r valid]
    constructor
    · rintro ⟨x,h,e⟩; rwa [show n-m = x by omega]
    · exact fun h => ⟨_,h,by omega⟩
  have ex := (Game.physical g.canonical (stoneLeast hm r valid).2.2.1 (n-m)).trans
    (stoneException hm r valid next hn)
  have := Game.threeValues g.canonical (n-m)
  simp only [← ex, pos]
  split <;> split <;> omega

end Audit.Greedy
