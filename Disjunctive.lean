import Mover

/-! Mixed-protocol sums, G Proposition 2.3. A turn leaves one survivor.
    Each heap carries its own rule predicate, threshold and order of play. -/
namespace Audit.SumGame

structure Heap where
  game : Game
  moverSplits : Bool
  size : ℕ

noncomputable def Heap.score (h : Heap) (x : ℕ) :=
  if h.moverSplits then h.game.mover x else h.game.value x

/-- The mover can guarantee predicate P of the surviving part.
    For an opponent split, a counterexample is a split all of whose parts
    fail P. For a mover split, the chosen split must satisfy P everywhere. -/
def Can (h : Heap) (P : ℕ → Prop) :=
  if h.moverSplits then h.game.Hit P h.size
  else h.game.A ≤ h.size ∧ ¬ h.game.Hit (fun y => ¬ P y) h.size

/-- Only continuations at strictly smaller heaps are relevant. -/
theorem canCongr {P Q : ℕ → Prop} (h : Heap)
    (eq : ∀ y, y < h.size → (P y ↔ Q y)) : Can h P ↔ Can h Q := by
  have aux {U V : ℕ → Prop} (e : ∀ y, y < h.size → (U y ↔ V y)) :
      h.game.Hit U h.size → h.game.Hit V h.size := by
    rintro ⟨k,c,n,w,d,s⟩
    have := h.game.valid _ _ w
    exact ⟨k,c,n,w,d,monoSum s fun i l => (e i (by omega)).mp⟩
  unfold Can
  split
  · exact ⟨aux eq,aux (fun y u => (eq y u).symm)⟩
  · exact and_congr_right fun _ => not_congr
      ⟨aux (fun i u => not_congr (eq i u)),aux (fun i u => not_congr (eq i u).symm)⟩

/-- The current heap score cannot be guaranteed under either protocol. -/
theorem missing (h : Heap) :
    ¬ Can h (fun y => h.score y = h.score h.size) := by
  by_cases t : h.moverSplits = true
  · simp only [Can,Heap.score,if_pos t]
    exact h.game.moverLaw.missing _
  · simp only [Can,Heap.score,if_neg t]
    exact fun v => v.2 (h.game.canonical.missing _ v.1)

/-- Every smaller score can be guaranteed. In particular the chosen
    heap is playable whenever this lemma applies. -/
theorem lower (h : Heap) (v : ℕ) (l : v < h.score h.size) :
    Can h (fun y => h.score y = v) := by
  by_cases t : h.moverSplits = true
  · simp only [Can,Heap.score,if_pos t] at l ⊢
    exact h.game.moverLaw.lower _ _ l
  · simp only [Can,Heap.score,if_neg t] at l ⊢
    have a : h.game.A ≤ h.size := by
      by_contra hn
      rw [h.game.canonical.terminal _ (by omega)] at l
      omega
    exact ⟨a,h.game.canonical.lower _ a _ l⟩

/-- A smaller target for an XOR can be reached by decreasing one operand.
    Divide by two until the deciding bit is the units bit. -/
theorem reduceXor (x y z : ℕ) (lt : z < x ^^^ y) :
    z ^^^ y < x ∨ x ^^^ z < y := by
  by_cases d : z/2 < x/2 ^^^ y/2
  · rcases reduceXor (x/2) (y/2) (z/2) d with h|h
    · left; rw [← Nat.xor_div_two] at h; omega
    · right; rw [← Nat.xor_div_two] at h; omega
  rw [← Nat.xor_div_two] at d
  have bit : (x ^^^ y)%2 = 1 := by omega
  have zb : z%2 = 0 := by omega
  rw [Nat.xor_mod_two_eq_one] at bit
  by_cases a : x%2 = 1
  · left
    have e : (z ^^^ y)/2 = x/2 := by
      rw [Nat.xor_div_two,show z/2 = (x ^^^ y)/2 by omega,Nat.xor_div_two,
        Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
    have u : (z ^^^ y)%2 ≠ 1 := by rw [ne_eq,Nat.xor_mod_two_eq_one]; omega
    omega
  · right
    have e : (x ^^^ z)/2 = y/2 := by
      rw [Nat.xor_div_two,show z/2 = (x ^^^ y)/2 by omega,Nat.xor_div_two,
        ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
    have u : (x ^^^ z)%2 ≠ 1 := by rw [ne_eq,Nat.xor_mod_two_eq_one]; omega
    omega
termination_by x ^^^ y
decreasing_by rw [← Nat.xor_div_two]; omega

noncomputable def nim : List Heap → ℕ
  | [] => 0
  | h :: t => h.score h.size ^^^ nim t

def mass : List Heap → ℕ
  | [] => 0
  | h :: t => h.size + mass t

/-- Every smaller target XOR can be obtained by decreasing a single score. -/
theorem chooseHeap (p : List Heap) (z : ℕ) (lt : z < nim p) :
    ∃ l h r, p = l ++ h :: r ∧ (nim l ^^^ z) ^^^ nim r < h.score h.size := by
  induction p generalizing z with
  | nil => simp [nim] at lt
  | cons h t ih =>
    rw [nim] at lt
    rcases reduceXor _ _ _ lt with e|e
    · exact ⟨[],h,t,rfl,by simpa [nim]⟩
    obtain ⟨l,g,r,d,w⟩ := ih _ e
    refine ⟨h::l,g,r,by rw [d]; rfl,?_⟩
    rw [nim,Nat.xor_comm (h.score h.size),Nat.xor_assoc (nim l)]
    exact w

/-- A marked heap splits the total mass additively. -/
theorem massAt (l r : List Heap) (h : Heap) :
    mass (l ++ h :: r) = mass l + (h.size + mass r) := by
  induction l with
  | nil => simp [mass]
  | cons i l ih => simp only [List.cons_append,mass,ih]; omega

/-- A marked heap makes the nim-sum zero exactly at the complementary score. -/
theorem nimAt (l r : List Heap) (h : Heap) :
    nim (l ++ h :: r) = 0 ↔ h.score h.size = nim l ^^^ nim r := by
  have add (a b : List Heap) : nim (a++b) = nim a ^^^ nim b := by
    induction a with
    | nil => simp [nim]
    | cons i a ih => simp [nim,ih,Nat.xor_assoc]
  rw [add,nim]
  constructor
  · intro e
    have t := congrArg (fun i : ℕ => (nim l ^^^ i) ^^^ nim r) e
    simp only [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.xor_zero] at t
    rwa [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at t
  · intro e
    rw [e,Nat.xor_assoc (nim l) (nim r),Nat.xor_self,Nat.xor_zero,Nat.xor_self]

/-- Play is finite. The mover marks a heap and must guarantee that the
    next player has no winning strategy on the resulting position. -/
def Wins (p : List Heap) : Prop :=
  ∃ l h r, p = l ++ h :: r ∧ Can h (fun y => y < h.size ∧
    ∀ _d : mass (l ++ {h with size := y} :: r) < mass p,
      ¬ Wins (l ++ {h with size := y} :: r))
termination_by mass p

/-- Proposition 2.3, with arbitrary rules and protocols in the same sum. -/
theorem mixedXor (p : List Heap) : Wins p ↔ nim p ≠ 0 := by
  induction p using (measure mass).wf.induction with
  | h p ih =>
    rw [Wins]
    have move (l : List Heap) (h : Heap) (r : List Heap) (e : p = l ++ h :: r) :
        Can h (fun y => y < h.size ∧
          ∀ _d : mass (l ++ {h with size := y} :: r) < mass p,
            ¬ Wins (l ++ {h with size := y} :: r)) ↔
          Can h (fun y => h.score y = nim l ^^^ nim r) := by
      apply canCongr
      intro y lt
      have d : mass (l ++ {h with size := y} :: r) < mass p := by
        rw [e,massAt,massAt]; exact Nat.add_lt_add_left (Nat.add_lt_add_right lt _) _
      have iff : (¬Wins (l ++ {h with size := y} :: r)) ↔ h.score y = nim l ^^^ nim r := by
        rw [ih _ d,not_ne_iff,nimAt]; rfl
      exact ⟨fun a => iff.mp (a.2 d), fun a => ⟨lt,fun _ => iff.mpr a⟩⟩
    constructor
    · rintro ⟨l,h,r,e,w⟩ zero
      have m := (move l h r e).mp w
      rw [e,nimAt] at zero
      rw [← zero] at m
      exact missing h m
    · intro nz
      obtain ⟨l,h,r,e,lt⟩ := chooseHeap p 0 (by omega)
      rw [Nat.xor_zero] at lt
      exact ⟨l,h,r,e,(move l h r e).mpr (lower h _ lt)⟩

end Audit.SumGame
