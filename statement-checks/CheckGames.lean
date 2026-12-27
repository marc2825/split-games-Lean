import KeepOne
import Disjunctive
import Stone
import InverseBinary
import Sharpness
import FirstChange
import FixedArity
import Physical
import Unbounded
import Endpoints
import ShortSharp

/-! Manuscript checks for Who splits the heap?
Run from the project root after the build, keeping this file outside the root.
Each declaration below has an explicit target. All identifiers refer to the
accompanying sources. These checks are clients of the proofs, not inputs to them. -/

namespace PaperG
open Audit Audit.Digit Audit.Greedy
open Classical

/-- Any rule predicate with the paper's positive costs and arities and a
playable threshold supplies the minimum data required by the Lean structure.
A common bound on both coordinates expresses finiteness. -/
theorem input (R : ℕ → ℕ → Prop) (A : ℕ)
    (valid : ∀ k c, R k c → 2 ≤ k ∧ 1 ≤ c)
    (finite : ∃ M, ∀ k c, R k c → k ≤ M ∧ c ≤ M)
    (play : ∃ k c, R k c ∧ c ≤ A) :
    ∃ g : Game, g.rule = R ∧ g.A = A ∧ Bounded g := by
  obtain ⟨k,c,r,h⟩ := play
  have costs : ∃ v, ∃ i, R i v := ⟨c,k,r⟩
  let s := Nat.find costs
  have arities : ∃ i, R i s := Nat.find_spec costs
  have totals : ∃ v, ∃ i j, R i j ∧ v = i*A+j := ⟨_,k,c,r,rfl⟩
  let g : Game := {
    rule := R
    A := A
    s := s
    d := Nat.find arities
    D := Nat.find totals
    valid := fun i j u => ⟨(valid i j u).1,(valid i j u).2,
      Nat.find_min' costs ⟨i,u⟩,Nat.find_min' totals ⟨i,j,u,rfl⟩⟩
    least := Nat.find_spec arities
    first := fun _ u => Nat.find_min' arities u
    play := le_trans (Nat.find_min' costs ⟨k,r⟩) h
    attains := Nat.find_spec totals }
  exact ⟨g,rfl,rfl,finite⟩

variable {g : Game} {b c k m q s h p : ℕ} {K C : ℕ → Prop}

/-- The boundedness assumption gives an actual maximum for nonempty
sets of natural numbers. -/
theorem maximum (P : ℕ → Prop) (ex : ∃ i, P i)
    (bound : ∃ B, ∀ i, P i → i ≤ B) :
    ∃ j, P j ∧ ∀ i, P i → i ≤ j := by
  let n := Nat.find bound
  have ub : ∀ i, P i → i ≤ n := Nat.find_spec bound
  refine ⟨n,?_,ub⟩
  by_contra hn
  obtain ⟨i,hi⟩ := ex
  have i1 := ub i hi
  have ne : i ≠ n := fun e => hn (e ▸ hi)
  have smaller : ∀ j, P j → j ≤ n-1 := by
    intro j hj
    have := ub j hj
    have : j ≠ n := fun e => hn (e ▸ hj)
    omega
  have : n ≤ n-1 := Nat.find_min' bound smaller
  omega

/-- The two periods and maximum arity exist for every bounded game.
No equality of the first gap with the maximum plus one is assumed. -/
theorem parameters (finite : Bounded g) :
    (∃ b, MaxArity g b) ∧ (∃ q, Gap g q) ∧ (∃ q, MaxPeriod g q) := by
  obtain ⟨M,u⟩ := finite
  have e := g.least
  have ar := maximum (fun i => ∃ j, g.rule i j) ⟨g.d,g.s,e⟩
    ⟨M,by rintro i ⟨j,r⟩; exact (u i j r).1⟩
  let P := fun x => ∃ i j, g.rule i j ∧ j+i*(g.s-1) = x
  have l : ∃ x, P x := ⟨_,g.d,g.s,e,rfl⟩
  have b : ∃ B, ∀ x, P x → x ≤ B := by
    refine ⟨M+M*(g.s-1),?_⟩
    rintro x ⟨i,j,r,rfl⟩
    exact Nat.add_le_add (u i j r).2 (Nat.mul_le_mul_right _ (u i j r).1)
  obtain ⟨x,⟨i,j,r,d⟩,top⟩ := maximum P l b
  have lim (a v : ℕ) (w : g.rule a v) : v+a*(g.s-1) ≤ x :=
    top _ ⟨a,v,w,rfl⟩
  obtain ⟨z,v,cap⟩ := ar
  refine ⟨⟨z,v,fun a t w => cap _ ⟨t,w⟩⟩,?_,⟨x+1,
    fun a t w => Nat.lt_succ_of_le (lim a t w),i,j,r,by omega⟩⟩
  have ex : ∃ y, g.s ≤ y ∧ ¬Terminal g y := by
    have := lim _ _ e
    refine ⟨x+1,by omega,?_⟩
    rintro ⟨a,t,w,_,le⟩
    have := lim _ _ w
    omega
  have good := Nat.find_spec ex
  have first : Terminal g g.s := ⟨_,_,e,le_rfl,Nat.le_add_right _ _⟩
  refine ⟨Nat.find ex,lt_of_le_of_ne good.1 (fun he => good.2 (he ▸ first)),?_,good.2⟩
  intro y hy lt
  by_contra no
  exact (Nat.not_le_of_lt lt) (Nat.find_min' ex ⟨hy,no⟩)

/-- Proposition 2.3 permits either protocol on each of any number of heaps. -/
theorem p23 (xs : List SumGame.Heap) :
    SumGame.Wins xs ↔ SumGame.nim xs ≠ 0 := SumGame.mixedXor xs

/-- Theorem 3.1 for any solution of the greedy equation, including the
empty exception set, the tail, and the physical specialization. -/
theorem t31 (W : ℕ → Prop) (w : g.Greedy W) (x : ℕ) :
    (W x ↔ g.value x ≠ 0) ∧ g.value x ≤ 2 ∧ (g.D ≤ x → g.value x ≤ 1) ∧
    (g.value x = 2 → g.T x) ∧ (g.value x = 2 ↔ g.exceptional x) ∧
    g.value x = (if W x then 1 else 0) + (if g.exceptional x then 1 else 0) ∧
    (Physical g → (g.value x = 2 ↔ g.T x)) := by
  obtain ⟨V,u,all⟩ := g.threeValueTheorem
  have eq := Game.greedyUnique w u
  subst W
  obtain ⟨a,b,c,d⟩ := all x
  exact ⟨by
    have supp : V = (fun n => g.value n ≠ 0) := Game.greedyUnique u (Game.support g.canonical)
    rw [supp],
    a,b,c,g.exceptionFormula x,d,fun p => Game.physical g.canonical (p _ _ g.least) x⟩

/-- Corollary 3.2. The absent second arity is encoded by none. -/
theorem c32 {a n : ℕ} {e : Option ℕ} (hm : 1 ≤ m) (r : NoDiscards g K m a)
    (v : ∀ j, K j → 2 ≤ j) (next : Next K g.d e) (hn : m ≤ n) :
    g.value (n-m) = (if Audit.Greedy.W K a n then 1 else 0) +
      (if g.d*(a-1)+1 ≤ n ∧ n < g.d*a ∧ a ≤ n ∧ Before m n e then 1 else 0) :=
  physicalStones hm r v next hn

/-- Lemma 4.1. Both parameters are forced and the zero test is equivalent
to exact coverage of the positive blocks. -/
theorem l41 (hs : 1 ≤ s) (lt : s < q) (v : g.mover = color b s q) :
    s = g.s ∧ Gap g q ∧
    ((∀ x, g.Force (color b g.s q) x 0 ↔ g.s ≤ x%q) ↔
      ∀ i j, g.rule i j → g.s ≤ j%q ∧ j%q+i*(g.s-1) < q) := by
  obtain ⟨u,w⟩ := forcedGap hs lt (Game.moverUnique.mpr v)
  exact ⟨u,w,zeroIff w b⟩

/-- Theorem 4.2(a). q is the first gap. The specified-base form recovers
the maximizing arity without assuming it for the proposed base. -/
theorem t42a (f : Bounded g) (gap : Gap g q) (l : 2 < q) (mb : MaxArity g b) :
    (Representable g ↔ ZeroTest g q ∧ ArityTest g b q ∧ Coverage g b q) ∧
    ∀ d, 2 ≤ d → g.mover = color d g.s q → d = b := by
  refine ⟨inverseLargeIff f gap l mb,?_⟩
  intro d hd eq
  have md := ((inverseLarge f gap l hd).mp eq).1
  obtain ⟨i,u⟩ := mb.1
  obtain ⟨j,w⟩ := md.1
  exact le_antisymm (mb.2 _ _ w) (md.2 _ _ u)

/-- Theorem 4.2(b). The factor left after division by the power of two is odd. -/
theorem t42b (f : Bounded g) (gap : Gap g 2) :
    (Representable g ↔ g.rule 2 1 ∧ ∀ i j, g.rule i j → j%2 = 1 ∧ (i%2 = 0 → j = i-1)) ∧
    (∀ d, 2 ≤ d → g.mover = color d g.s 2 → d = 2) ∧
    (Representable g → ∀ x, ∃ u, x+1 = 2^(g.mover x)*(2*u+1)) :=
  ⟨inverseTwoIff f gap,fun _ hd v => ((inverseTwo f gap hd).mp v).1,
   fun v => moverValuation f gap ((inverseTwoIff f gap).mp v)⟩

/-- Lemma 5.1. The second interval is signed even when its endpoints are negative. -/
theorem l51 (hb : 2 ≤ b) (hk : 2 ≤ k) (j : ℕ) :
    {n | SumOf (D b j) k n} = Set.Icc (k*rep b j) (k*(b^j-1)) ∧
    {x : ℤ | ∃ d n : ℕ, D b j d ∧ SumOf (D b j) k n ∧ x = (d:ℤ)-n} =
      Set.Icc ((rep b j:ℤ)-k*((b:ℤ)^j-1)) (((b:ℤ)^j-1)-k*(rep b j:ℤ)) :=
  ⟨sumsetDigitsSet hb hk j,diffDigitsSet hb hk j⟩

/-- Lemma 5.2. The candidate split uses its actual carry. Safety is
quantified over all heights, including zero. -/
theorem l52 (hb : 2 ≤ b) (hk : 2 ≤ k) (hp : Carry s q k c p) :
    (∀ j, SameSplit b s q k c p j ↔
      ∃ n, SumOf (D b j) k n ∧ D b j ((n+p)%b^(j+1))) ∧
    (3 ≤ b → (Safe b k p ↔ (k = b ∧ 1 ≤ p ∧ p < b) ∨
      (k = b-1 ∧ ∃ i r, p = b*i+r ∧ 1 ≤ r ∧ r < b ∧ ∀ j, i/b^j%b ≤ 1))) ∧
    (k%2 = 0 → (Safe 2 k p ↔ p = k-1)) ∧
    (k%2 = 1 → (Safe 2 k p ↔ p%2 = 1)) :=
  ⟨fun _ => splitIffClash hb hp,fun h => safeLargeBase h hk,safeEven hk,safeOdd hk⟩

/-- Lemma 5.3. Derive the safety premise from equality of the actual
values with the binary candidate. -/
theorem l53 (hq : 2 < q) (z : ZeroTest g q) (r : g.rule k c) :
    (∃ v, Carry g.s q k c v) ∧ (g.mover = color 2 g.s q →
      k = 2 ∧ ∀ v, Carry g.s q k c v ↔ v = 1) :=
  ⟨active hq z r,fun eq => binaryActive hq z
    (rulesNecessary (by decide : 2 ≤ 2) (Game.moverUnique.mpr eq)) r⟩

/-- Theorem 6.1. The prefix uses the maximum terminal sum, even when
some smaller sums are missing. -/
theorem t61 (mb : MaxArity g b) (mq : MaxPeriod g q) :
    (g.mover = color b g.s q ↔ ∀ x, x < b*q → g.mover x = color b g.s q x) ∧
    ((∀ x, x < b*q → g.mover x = color b g.s q x) ↔
      (∀ x, Terminal g x ↔ g.s ≤ x ∧ x < q) ∧
      (∀ i j, g.rule i j → i = b-1 ∨ i = b) ∧
      (∀ i j, g.rule i j → q ≤ i*g.s+j) ∧ ∃ j, g.rule b j ∧ b-1 ≤ j) :=
  sharpPrefix mb mq

/-- Proposition 6.2. Check the entire interval preceding the last point
and the two different values at that point. -/
theorem p62 (hb : 3 ≤ b) :
    let r := sharpGame b hb
    let n := b*(b-2)-1
    (∀ i j, r.rule i j ↔ (i = b-1 ∨ i = b) ∧ j = b-2) ∧
    MaxPeriod r n ∧ (∀ x, x < b*n-1 → r.mover x = color b (b-2) n x) ∧
    r.mover (b*n-1) = 1 ∧ color b (b-2) n (b*n-1) = 2 :=
  ⟨fun _ _ => Iff.rfl,(prefixSharp b hb).2⟩

/-- Corollary 7.1. State the first change in stones n rather than excess n-1. -/
theorem c71 :
    (Added g C → (g.mover = original.mover ↔
      ∀ j, C j → ∃ i, Bits 3 i ∧ (j = 6*i+2 ∨ j = 6*i+3))) ∧
    Counts (fun j => 1 ≤ j ∧ j ≤ 6*3^h ∧ AllowedCost j) (2^(h+1)) ∧
    (Added g (fun j => j = c) → (c = 12*3^h+2 ∨ c = 12*3^h+3) →
      (∀ n, 1 ≤ n → n < 21*3^h → g.mover (n-1) = original.mover (n-1)) ∧
      g.mover (21*3^h-1) ≠ original.mover (21*3^h-1)) := by
  refine ⟨fun r => ternaryIff r,countCosts h,?_⟩
  intro r v
  obtain ⟨u,_,w⟩ := firstChange r v
  exact ⟨fun n nl nu => u _ (by omega),ne_of_gt w⟩

/-- Proposition 7.3. Fixed arity with discards, a single cost, and all
multi-arity physical games without discards. -/
theorem p73 (hm : 1 ≤ m) :
    (Fixed g b c → b-1 ≤ g.s → (Representable g ↔ c-g.s ≤ b-1)) ∧
    ((∀ i j, g.rule i j ↔ i = b ∧ j = (b-1)*m) →
      g.s = (b-1)*m ∧ g.mover = color b g.s (b*(g.s-1)+g.s+1)) ∧
    (Bounded g → Plain g K m → (∃ i j, K i ∧ K j ∧ i < j) →
      (Representable g ↔ m = 1 ∧ ((∃ i, 3 ≤ i ∧ Pair K i) ∨ EvenFamily K))) ∧
    (Bounded g → Plain g K 1 → EvenFamily K →
      ∀ n, 1 ≤ n → ∃ u, n = 2^(g.mover (n-1))*(2*u+1)) :=
  ⟨fixedIff,singlePhysical hm,fun f => plainIff f hm,evenStones⟩

/-- Proposition 7.4 includes both stated special cases. -/
theorem p74 :
    (g.rule k c → k-1 ∣ c → ∀ B, ∃ x, B < g.mover x) ∧
    (g.rule 2 c → ∀ B, ∃ x, B < g.mover x) ∧
    (Plain g K m → ∀ B, ∃ x, B < g.mover x) := by
  refine ⟨Game.unbounded,fun r => Game.unbounded r (one_dvd c),?_⟩
  intro r
  exact Game.unbounded g.least ⟨m,((r _ _).mp g.least).2⟩

/-- Proposition 8.1. Express both extrema as witness conditions. -/
theorem p81 (hq : 2 < q) (mb : MaxArity g b) (z : ZeroTest g q) (ar : ArityTest g b q) :
    Coverage g b q ↔ (∃ i j, g.rule i j ∧ i*g.s+j ≤ q+g.s) ∧
      ∃ j, g.rule b j ∧ b-1 ≤ j := endpointTest hq mb z ar

/-- Proposition 8.2. The test includes L. The lower-bound example
agrees strictly before L and fails at L for every b at least two. -/
theorem p82 (hb : 2 ≤ b) :
    (MaxArity g b → MaxPeriod g q → (∀ i j, g.rule i j → i-1 ≤ j) →
      (∀ x, x ≤ (if b ≤ 3 then q-1 else (b-1)*q+g.s) → g.mover x = color b g.s q x) →
      g.mover = color b g.s q) ∧
    (∃ r n, SharpAt r b n) := by
  refine ⟨?_,physicalSharp b hb⟩
  intro mb mq u h
  exact shortTest mb mq u (fun x hx => h x (Nat.le_of_lt_succ hx))

/-- The deletion game in Section 4 keeps all children in play. -/
theorem deletion (hm : 1 ≤ m) (valid : ∀ i, K i → 2 ≤ i) (xs : List ℕ)
    (legal : ∀ x ∈ xs, m ≤ x) :
    ¬ Audit.KeepOne.Wins K m xs ↔ ∀ x ∈ xs, Audit.Greedy.W K m x :=
  Audit.KeepOne.losing hm valid xs legal

end PaperG

#print axioms PaperG.input
#print axioms PaperG.maximum
#print axioms PaperG.parameters
#print axioms PaperG.p23
#print axioms PaperG.t31
#print axioms PaperG.c32
#print axioms PaperG.l41
#print axioms PaperG.t42a
#print axioms PaperG.t42b
#print axioms PaperG.l51
#print axioms PaperG.l52
#print axioms PaperG.l53
#print axioms PaperG.t61
#print axioms PaperG.p62
#print axioms PaperG.c71
#print axioms PaperG.p73
#print axioms PaperG.p74
#print axioms PaperG.p81
#print axioms PaperG.p82
#print axioms PaperG.deletion
