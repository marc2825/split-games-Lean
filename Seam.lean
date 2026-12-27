import PartA

/-! Intervals for the initial block and its isolated point, Lemma 3.3. -/
namespace Squares
open Audit

/-- Every integer between the two endpoints has property P. -/
def Span (P : ℤ → Prop) (l r : ℤ) := ∀ x, l ≤ x → x ≤ r → P x

/-- Join two overlapping or adjacent intervals of integers. -/
theorem joinSpan {P : ℤ → Prop} {a b c d : ℤ}
    (u : Span P a b) (v : Span P c d) (w : c ≤ b+1) : Span P a d := by
  intro x l h
  by_cases t : x ≤ b
  · exact u x l t
  exact v x (by omega) h

/-- Sweep intervals with consecutive integer indices. -/
theorem sweep {P : ℤ → Prop} {l r : ℤ → ℤ} {i j : ℤ} (ij : i ≤ j)
    (each : ∀ v, i ≤ v → v ≤ j → Span P (l v) (r v))
    (link : ∀ v, i ≤ v → v < j → l (v+1) ≤ r v+1) : Span P (l i) (r j) := by
  suffices ∀ n : ℕ, i+n ≤ j → Span P (l i) (r (i+n)) by
    simpa only [show i+((j-i).toNat:ℤ) = j by omega] using this (j-i).toNat (by omega)
  intro n
  induction n with
  | zero =>
    simp only [Nat.cast_zero,add_zero]; exact each i le_rfl
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc]
    intro u
    exact joinSpan (ih (by omega)) (each _ (by omega) u) (link _ (by omega) (by omega))

namespace Seam
variable {a k n : ℕ} {j : ℤ}

def lo (a k j : ℤ) := k*a+j*(3*a-1)
def hi (a k j : ℤ) := k*(2*a-1)+2*a*j

/-- Exactly j copies of p, and all remaining summands from I. The order of
    summands is immaterial. -/
def Copies (a k n : ℕ) (j : ℤ) :=
  0 ≤ j ∧ j ≤ k ∧ ∃ z, SumOf (Initial a) (k-j.toNat) z ∧
    (n:ℤ) = j*(4*a-1)+(z:ℤ)

/-- The exact interval for a prescribed number of isolated summands. -/
theorem copiesIff (ha : 2 ≤ a) (jl : 0 ≤ j) (ju : j ≤ k) :
    Copies a k n j ↔ lo a k j ≤ n ∧ (n:ℤ) ≤ hi a k j := by
  have m : ((k-j.toNat:ℕ):ℤ) = k-j := by omega
  have h : ((2*a-1:ℕ):ℤ) = 2*a-1 := by omega
  constructor
  · rintro ⟨_,_,z,s,e⟩
    obtain ⟨l,u⟩ := sumBounds (l:=a) (u:=2*a-1) s (fun _ _ v => v)
    have ll := Int.ofNat_le.mpr l
    have uu := Int.ofNat_le.mpr u
    rw [Int.natCast_mul,m] at ll
    rw [Int.natCast_mul,m,h] at uu
    unfold lo hi
    constructor <;> linarith only [ll,uu,e]
  · rintro ⟨l,u⟩
    unfold lo hi at *
    let z := (n:ℤ)-j*(4*a-1)
    have z0 : 0 ≤ z := by
      have a0 := mul_nonneg (sub_nonneg.mpr ju) (Int.natCast_nonneg a)
      unfold z; linarith only [l,a0]
    refine ⟨jl,ju,z.toNat,interval (l:=a) (u:=2*a-1) (fun _ h t => ⟨h,t⟩) _ _ ?_ ?_,?_⟩
    · rw [← Int.ofNat_le,Int.natCast_mul,m,Int.toNat_of_nonneg z0]
      unfold z; linarith only [l]
    · rw [← Int.ofNat_le,Int.natCast_mul,m,h,Int.toNat_of_nonneg z0]
      unfold z; linarith only [u]
    · rw [Int.toNat_of_nonneg z0]; unfold z; ring

/-- All block sums arise by counting the copies of p. -/
theorem decompose (ha : 2 ≤ a) :
    SumOf (Block a (4*a-1)) k n ↔ ∃ j, Copies a k n j := by
  have p : ((4*a-1:ℕ):ℤ) = 4*a-1 := by omega
  constructor
  · intro s
    induction k generalizing n with
    | zero => change n = 0 at s; exact ⟨0,by simp [Copies,SumOf,s]⟩
    | succ k ih =>
      obtain ⟨x,y,rfl,w,v⟩ := s
      obtain ⟨j,l,u,z,b,e⟩ := ih v
      rcases w with i|rfl
      · refine ⟨j,l,by omega,x+z,?_,by push_cast; omega⟩
        rw [show k+1-j.toNat = k-j.toNat+1 by omega]
        exact ⟨x,z,rfl,i,b⟩
      · refine ⟨j+1,by omega,by omega,z,?_,?_⟩
        · rwa [show k+1-(j+1).toNat = k-j.toNat by omega]
        · rw [Int.natCast_add,p,e]; ring
  · rintro ⟨j,l,u,z,b,e⟩
    suffices ∀ r y : ℕ, SumOf (Initial a) r y → ∀ t : ℕ,
        SumOf (Block a (4*a-1)) (r+t) (t*(4*a-1)+y) by
      have d : (j.toNat:ℤ) = j := by omega
      have eq : n = j.toNat*(4*a-1)+z := by
        rw [← Int.ofNat_inj,Int.natCast_add,Int.natCast_mul,d,p,e]
      simpa only [show k-j.toNat+j.toNat = k by omega,← eq] using this _ _ b j.toNat
    intro r y s t
    induction t with
    | zero => simp only [Nat.add_zero,Nat.zero_mul,Nat.zero_add]; exact monoSum s fun _ _ i => .inl i
    | succ t ih =>
      rw [← Nat.add_assoc,Nat.succ_mul t]
      exact ⟨4*a-1,t*(4*a-1)+y,by omega,.inr rfl,ih⟩

end Seam
end Squares
