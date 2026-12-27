import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- All tests are over the integers. In particular the ceiling for k = 2
   is zero. No conversion to truncated subtraction on Nat is made. -/
namespace Squares
def Branch (m d : ℤ) := (m = 6 ∧ d = 0) ∨ (m = 6 ∧ d = 1) ∨ (m = 7 ∧ d = -1)
def W (m d k : ℤ) := (k-3+(m+d)-1)/(m+d)
def Z (m d k : ℤ) := ((m+d)*W m d k+1-k)%2
def B (m d k : ℤ) := (k+1-(m-d)*W m d k-3*Z m d k)/2
def Test (m d k a : ℤ) := B m d k * (a-1) ≥ W m d k + Z m d k
def X0 (m w r z a : ℤ) := (m*w-r+z)*(a-1)+(w+z)
def Box0 (m d k a : ℤ) : Prop :=
  ∃ w r z : ℤ, -1 ≤ r ∧ r ≤ k ∧ 2*r+z = (m+d)*w+1-k ∧
    -(a-1) ≤ X0 m w r z a ∧ X0 m w r z a ≤ k*(a-1) ∧
    -(a-1) ≤ z*a ∧ z*a ≤ k*(a-1)

variable {m d k a t : ℤ}
set_option maxHeartbeats 1600000
/-- For winding zero the canonical parity choice optimizes the box inequalities. -/
theorem zeroBox (br : Branch m d) (ha : 2 ≤ a) (hk : 2 ≤ k) :
    Box0 m d k a ↔ Test m d k a := by
  have pos : 0 ≤ a-1 := by omega
  unfold Test
  constructor
  · rintro ⟨w,r,z,hr,_,eq,_,hi,hz,_⟩
    have zp : 0 ≤ z := by
      by_contra hn
      linarith only [hz,mul_le_mul_of_nonneg_right (show z ≤ -1 by omega) (show 0 ≤ a by omega)]
    have opt : d*w+1-r-2*z ≤ B m d k ∧ W m d k + Z m d k ≤ w+z := by
      unfold B Z W
      rcases br with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at eq ⊢ <;>
        first | omega | (by_cases h : w = (k-3+7-1)/7 <;> omega)
    unfold X0 at hi
    linarith only [hi,congrArg (fun i : ℤ => i*(a-1)) eq,
      mul_le_mul_of_nonneg_right opt.1 pos,opt.2]
  · intro ht
    let w := W m d k
    let z := Z m d k
    let r := ((m+d)*w+1-k-z)/2
    have data : 0 ≤ w ∧ 0 ≤ z ∧ z ≤ 1 ∧ -1 ≤ r ∧ r ≤ k ∧ 0 ≤ m*w-r+z ∧
        2*r+z = (m+d)*w+1-k ∧ B m d k = d*w+1-r-2*z := by
      unfold r w z B Z W
      rcases br with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num <;> omega
    obtain ⟨wp,zp,zu,rp,ru,lo,eq,b⟩ := data
    change B m d k * (a-1) ≥ w+z at ht
    rw [b] at ht
    refine ⟨w,r,z,rp,ru,eq,?_,?_,?_,?_⟩
    · unfold X0; linarith only [pos,mul_nonneg lo pos,wp,zp]
    · unfold X0; linarith only [congrArg (fun i : ℤ => i*(a-1)) eq,ht]
    · linarith only [pos,mul_nonneg zp (show 0 ≤ a by omega)]
    · linarith only [ha,mul_le_mul_of_nonneg_right hk pos,
        mul_le_mul_of_nonneg_right zu (show 0 ≤ a by omega)]

/-- Beyond the threshold a collision test reduces to the sign of B. -/
theorem stableCollision (br : Branch m d) (ha : 2 ≤ a) (hk : 2 ≤ k)
    (ne : k ≠ 3) (bound : k ≤ 4*a) :
    Test m d k a ↔ 1 ≤ B m d k := by
  have data : 0 < W m d k + Z m d k ∧
      (1 ≤ B m d k → W m d k + Z m d k ≤ a-1) := by
    unfold B Z W
    rcases br with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num <;> omega
  unfold Test
  constructor
  · intro h
    by_contra hn
    linarith only [h,data.1,mul_le_mul_of_nonneg_right
      (show B m d k ≤ 0 by omega) (show 0 ≤ a-1 by omega)]
  · intro h
    linarith only [data.2 h,mul_le_mul_of_nonneg_right h (show 0 ≤ a-1 by omega)]

/-- Beyond the threshold a gap test reduces to the sign of its slope. -/
theorem stableGap {j c : ℤ} (ha : 2 ≤ a) (hk : 5 ≤ k) (hc : 0 ≤ c ∧ c ≤ 1)
    (bound : j ≤ 4*a) :
    (4*k-6+2*c-j)*a ≥ k-1-c ↔ 1 ≤ 4*k-6+2*c-j := by
  let s := 4*k-6+2*c-j
  change s*a ≥ k-1-c ↔ 1 ≤ s
  constructor
  · intro h
    by_contra hn
    linarith only [h,mul_le_mul_of_nonneg_right (show s ≤ 0 by omega)
      (show 0 ≤ a by omega),hk,hc.2]
  · intro h
    have hs : k-1-c ≤ s+a-1 := by unfold s at *; omega
    linarith only [hs,mul_nonneg (show 0 ≤ s-1 by omega) (show 0 ≤ a-1 by omega)]

def G (t a : ℤ) := (4*t-6)*a-(t-1)
def H (t a : ℤ) := G t a-2*a+1
def M (m d t a : ℤ) := m*G t a+d*a+1
def D (t a : ℤ) := G t a+a
def X (m d k t a r u v : ℤ) := u*H t a-(k-1)*a-r*D t a-v*M m d t a
def S (m d k t a r u v : ℤ) := X m d k t a r u v + u*(a-1)+v
def Box (m d k t a : ℤ) : Prop := ∃ r u v : ℤ, -1 ≤ r ∧ r ≤ k ∧
  -(a-1) ≤ X m d k t a r u v ∧ X m d k t a r u v ≤ k*(a-1) ∧
  -(a-1) ≤ S m d k t a r u v ∧ S m d k t a r u v ≤ k*(a-1)

def T (m a : ℤ) := m*a-(m-1)
def U (m d a : ℤ) := (2*m+d)*a-(m-1)
def R (m d a : ℤ) := (m-d)*a-(m-d-2)
def P (m d t a : ℤ) := T m a * G t a + d*a*a-(d+1)*a

/-- Eliminate the auxiliary variable to relate the winding to the period. -/
theorem determinant (m d k t a r u v : ℤ) :
    (u-r-m*v)*P m d t a = U m d a * S m d k t a r u v -
      (m+d)*a * X m d k t a r u v + T m a*(k-1)*a + R m d a*r*a := by
  unfold P S X D M H G U T R
  ring

/-- Any feasible box has winding zero or one, and one requires a top length. -/
theorem winding (br : Branch m d) (ha : 2 ≤ a) (ht : 7 ≤ t)
    (hk : 2 ≤ k) (kt : k ≤ t) {r u v : ℤ} (hr : -1 ≤ r) (rr : r ≤ k)
    (xl : -(a-1) ≤ X m d k t a r u v) (xh : X m d k t a r u v ≤ k*(a-1))
    (sl : -(a-1) ≤ S m d k t a r u v) (sh : S m d k t a r u v ≤ k*(a-1)) :
    u-r-m*v = 0 ∨ (u-r-m*v = 1 ∧ t-1 ≤ k) := by
  have ap : 0 ≤ a := by omega
  have a2 := mul_nonneg ap ap
  have bd : 3*a ≤ T m a ∧ T m a ≤ 7*a ∧ 0 ≤ U m d a ∧ U m d a ≤ 13*a ∧
      0 ≤ R m d a ∧ R m d a ≤ 8*a ∧ 0 ≤ m+d ∧ (m+d)*(a-1)-T m a ≤ a := by
    unfold T U R
    rcases br with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num <;> omega
  obtain ⟨tl,tu,ul,uu,rl,ru,ld,aux⟩ := bd
  have tp : 0 < T m a := by omega
  have gp : (2*t+4)*a ≤ G t a := by
    unfold G
    linarith only [ht,mul_le_mul_of_nonneg_left ha (show 0 ≤ 2*t-10 by omega)]
  have rem : -a*a ≤ d*a*a-(d+1)*a := by
    rcases br with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> nlinarith [ha]
  have pb : (6*t+11)*a*a ≤ P m d t a := by
    unfold P
    linarith only [mul_le_mul_of_nonneg_left gp tp.le,rem,
      mul_le_mul_of_nonneg_right tl (mul_nonneg (show 0 ≤ 2*t+4 by omega) ap)]
  have large : (t+28)*a*a < P m d t a := by
    linarith only [pb,mul_pos (show 0 < 5*t-17 by omega)
      (mul_pos (show 0 < a by omega) (show 0 < a by omega))]
  have pp : 0 < P m d t a := lt_of_le_of_lt
    (mul_nonneg (mul_nonneg (show 0 ≤ t+28 by omega) ap) ap) large
  have id := determinant m d k t a r u v
  have ldp := mul_nonneg ld ap
  have low : 0 ≤ u-r-m*v := by
    by_contra hn
    have neg := mul_le_mul_of_nonneg_right (show u-r-m*v ≤ -1 by omega) pp.le
    have lowU := mul_le_mul_of_nonneg_left (show -a ≤ S m d k t a r u v by omega) ul
    linarith only [large,neg,id,lowU,mul_le_mul_of_nonneg_left xh ldp,
      mul_le_mul_of_nonneg_left hr (mul_nonneg rl ap),mul_le_mul_of_nonneg_right uu ap,
      mul_le_mul_of_nonneg_right ru ap,mul_le_mul_of_nonneg_right tu ap,
      mul_le_mul_of_nonneg_right aux (mul_nonneg (show 0 ≤ k by omega) ap),
      mul_le_mul_of_nonneg_right kt a2]
  have high : (u-r-m*v)*P m d t a ≤
      P m d t a + T m a*(6*a-1)-T m a*(4*a-1)*(t-k) := by
    have rest : U m d a*(k*(a-1))-(m+d)*a*(-(a-1))+T m a*(k-1)*a+R m d a*k*a =
        P m d t a + T m a*(6*a-1)-T m a*(4*a-1)*(t-k) := by
      unfold P G U T R; ring
    linarith only [id,rest,mul_le_mul_of_nonneg_left sh ul,
      mul_le_mul_of_nonneg_left xl ldp,mul_le_mul_of_nonneg_left rr (mul_nonneg rl ap)]
  have small : T m a*(6*a-1) < P m d t a := by
    linarith only [pb,tp,a2,mul_le_mul_of_nonneg_right tu ap,mul_le_mul_of_nonneg_right ht a2]
  have pc := mul_pos tp (show 0 < 4*a-1 by omega)
  have lim : u-r-m*v < 2 := by
    by_contra hn
    linarith only [high,small,mul_le_mul_of_nonneg_right (show 2 ≤ u-r-m*v by omega) pp.le,
      mul_nonneg pc.le (show 0 ≤ t-k by omega)]
  rcases (show u-r-m*v = 0 ∨ u-r-m*v = 1 by omega) with h|h
  · exact Or.inl h
  right
  refine ⟨h,?_⟩
  apply le_of_not_gt
  intro below
  have diff : 2 ≤ t-k := by omega
  rw [h] at high
  linarith only [high,mul_le_mul_of_nonneg_left diff pc.le,
    mul_pos tp (show 0 < 2*a-1 by omega)]

/-- At the largest length winding one is incompatible with both box bounds. -/
theorem excludeLast (br : Branch m d) (ha : 2 ≤ a) {r u v : ℤ} (rr : r ≤ t)
    (eq : u-r-m*v = 1) (xl : -(a-1) ≤ X m d t t a r u v)
    (sh : S m d t t a r u v ≤ t*(a-1)) : False := by
  let l := t-r
  have ids : t*(a-1) - S m d t t a r u v = (6-2*l+(m+d)*v)*a-1 ∧
      X m d t t a r u v + (a-1) = (3*l-6-(2*m+d)*v)*a+1-l+(m-1)*v := by
    rw [show u = 1+r+m*v by omega]
    unfold S X M D H G l; constructor <;> ring
  have h : 2*l ≤ 5+(m+d)*v := by
    by_contra hn
    linarith only [ids.1,sh,mul_nonpos_of_nonpos_of_nonneg
      (show 6-2*l+(m+d)*v ≤ 0 by omega) (show 0 ≤ a by omega)]
  have vp : 0 ≤ v := by
    rcases br with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at h <;> unfold l at h <;> omega
  by_cases zero : v = 0
  · rw [zero] at h ids xl
    simp only [mul_zero,add_zero,sub_zero] at h ids
    linarith only [ids.2,xl,show l ≤ 2 by omega,mul_le_mul_of_nonneg_left ha (show 0 ≤ 6-3*l by omega)]
  have b : 3-(m-d)*v ≤ 0 := by
    rcases br with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num <;> omega
  linarith only [ids.2,xl,show 1 ≤ v by omega,
    mul_le_mul_of_nonneg_right h (show 0 ≤ 3*a-1 by omega),
    mul_nonpos_of_nonpos_of_nonneg b (show 0 ≤ a-1 by omega)]

/-- Combine the winding cases with an explicit witness at length t minus one. -/
theorem boxCriterion (br : Branch m d) (ha : 2 ≤ a) (ht : 7 ≤ t)
    (hk : 2 ≤ k) (kt : k ≤ t) :
    Box m d k t a ↔ k = t-1 ∨ Test m d k a := by
  rw [← zeroBox br ha hk]
  constructor
  · rintro ⟨r,u,v,hr,rr,xl,xh,sl,sh⟩
    rcases winding br ha ht hk kt hr rr xl xh sl sh with h|⟨h,hi⟩
    · right
      let w := -v
      let z := (m+d)*w+1-k-2*r
      have eq : X m d k t a r u v = X0 m w r z a ∧ S m d k t a r u v = z*a := by
        rw [show u = r+m*v by omega]
        unfold S X M H D G X0 z w; constructor <;> ring
      rw [eq.1] at xl xh
      rw [eq.2] at sl sh
      exact ⟨w,r,z,hr,rr,by unfold z; omega,xl,xh,sl,sh⟩
    · left
      rcases (show k = t-1 ∨ k = t by omega) with h'|rfl
      · exact h'
      · exact False.elim (excludeLast br ha rr h xl sh)
  · rintro (eq|⟨w,r,z,hr,rr,f,xl,xh,sl,sh⟩)
    · subst k
      refine ⟨t-2,t-1,0,by omega,by omega,?_⟩
      have eq : X m d (t-1) t a (t-2) (t-1) 0 = 0 := by unfold X M H D G; ring
      unfold S
      rw [eq]
      have := mul_nonneg (show 0 ≤ t-1 by omega) (show 0 ≤ a-1 by omega)
      omega
    · refine ⟨r,r-m*w,-w,hr,rr,?_⟩
      have eq : X m d k t a r (r-m*w) (-w) = X0 m w r z a ∧
          S m d k t a r (r-m*w) (-w) = z*a := by
        rw [show z = (m+d)*w+1-k-2*r by omega]
        unfold S X M H D G X0; constructor <;> ring
      rw [eq.1,eq.2]
      exact ⟨xl,xh,sl,sh⟩

/-- Sums of n independent triples from [0,a-1]² × {0,1}. -/
def Inputs (a : ℤ) : Nat → ℤ → ℤ → ℤ → Prop
  | 0, x, s, r => x = 0 ∧ s = 0 ∧ r = 0
  | n+1, x, s, r => ∃ i j h, (0 ≤ i ∧ i ≤ a-1) ∧ (0 ≤ j ∧ j ≤ a-1) ∧
    (0 ≤ h ∧ h ≤ 1) ∧ Inputs a n (x-i) (s-j) (r-h)

/-- Independent sums of lattice coordinates fill the entire scaled box. -/
theorem inputsBounds (ha : 2 ≤ a) (n : Nat) (x s r : ℤ) :
    Inputs a n x s r ↔ (0 ≤ x ∧ x ≤ n*(a-1)) ∧ (0 ≤ s ∧ s ≤ n*(a-1)) ∧
      (0 ≤ r ∧ r ≤ (n:ℤ)) := by
  induction n generalizing x s r with
  | zero => simp [Inputs]; omega
  | succ n ih =>
    rw [Inputs, Nat.cast_succ,add_mul,one_mul]
    have := mul_nonneg (Int.natCast_nonneg n) (show 0 ≤ a-1 by omega)
    constructor
    · rintro ⟨i,j,h,hi,hj,hh,q⟩
      rw [ih] at q
      omega
    · intro h
      refine ⟨min x (a-1),min s (a-1),min r 1,by omega,by omega,by omega,?_⟩
      rw [ih]
      omega

def Collision (m d t a : ℤ) (n : Nat) : Prop :=
  ∃ i j h x s r u : ℤ, Inputs a 1 i j h ∧ Inputs a n x s r ∧
    (n:ℤ)*a+(s-x)*M m d t a+x+r*D t a - (a+(j-i)*M m d t a+i+h*D t a) =
    u*((a-1)*M m d t a + H t a)

/-- A modular collision of square points is equivalent to the two integer box constraints. -/
theorem geometricBox (ha : 2 ≤ a) (m d t : ℤ) (n : Nat) :
    Collision m d t a n ↔ Box m d n t a := by
  have pos := mul_nonneg (Int.natCast_nonneg n) (show 0 ≤ a-1 by omega)
  constructor
  · rintro ⟨i,j,h,x,s,r,u,b,c,q⟩
    rw [inputsBounds ha] at b c
    norm_num at b
    let v := (s-j)-(x-i)-u*(a-1)
    have ex : X m d n t a (r-h) u v = x-i := by unfold X v; linarith only [q]
    have es : S m d n t a (r-h) u v = s-j := by unfold S; rw [ex]; unfold v; ring
    refine ⟨r-h,u,v,by omega,by omega,?_⟩
    rw [ex,es]
    omega
  · rintro ⟨r,u,v,hr,rr,xl,xh,sl,sh⟩
    let x := X m d n t a r u v
    let s := S m d n t a r u v
    let i := max (-x) 0
    let j := max (-s) 0
    let h := max (-r) 0
    refine ⟨i,j,h,x+i,s+j,r+h,u,?_,?_,?_⟩
    · rw [inputsBounds ha]
      norm_num
      unfold i j h x s
      omega
    · rw [inputsBounds ha]
      unfold i j h x s
      omega
    · unfold s x S X
      ring

/-- Proposition 6.1. Classify all collisions for the three row spacings. -/
theorem collisionCriterion (br : Branch m d) (ha : 2 ≤ a) (ht : 7 ≤ t)
    (n : Nat) (hk : 2 ≤ (n:ℤ)) (kt : (n:ℤ) ≤ t) :
    Collision m d t a n ↔ (n:ℤ) = t-1 ∨ Test m d n a := by
  rw [geometricBox ha, boxCriterion br ha ht hk kt]

/-- Arithmetic conditions 2 and 3 with the row branch supplied separately. -/
def Checks (K : Nat → Prop) (m d a : ℤ) : Prop :=
  (∀ n, K n → ¬ Test m d n a) ∧
  ∀ i j : Nat, K i → K j → 5 ≤ i → i < j → (∀ h, i < h → h < j → ¬ K h) →
    ∀ c : ℤ, (K (i-1) → c = 1) → (¬ K (i-1) → c = 0) →
      (4*(i:ℤ)-6+2*c-j)*a ≥ (i:ℤ)-1-c

/-- The arithmetic tests in Theorem 1.1(b) are constant from the cutoff in Corollary 7.1. -/
theorem stableChecks {K : Nat → Prop} (br : Branch m d)
    (lengths : ∀ n, K n → 2 ≤ (n:ℤ) ∧ (n:ℤ) ≠ 3 ∧ (n:ℤ) ≤ t)
    {a b : ℤ} (ha : 2 ≤ a) (hb : 2 ≤ b) (ta : t ≤ 4*a) (tb : t ≤ 4*b) :
    Checks K m d a ↔ Checks K m d b := by
  have move : ∀ x y : ℤ, 2 ≤ x → 2 ≤ y → t ≤ 4*x → t ≤ 4*y →
      Checks K m d x → Checks K m d y := by
    rintro x y hx hy tx ty ⟨f,g⟩
    constructor
    · intro n hn q
      obtain ⟨h,e,l⟩ := lengths n hn
      exact f n hn ((stableCollision br hx h e (l.trans tx)).2
        ((stableCollision br hy h e (l.trans ty)).1 q))
    · intro i j hi hj h l e c h1 h0
      have bc : 0 ≤ c ∧ c ≤ 1 := by
        by_cases p : K (i-1)
        · rw [h1 p]; omega
        · rw [h0 p]; omega
      have lim := (lengths j hj).2.2
      exact (stableGap hy (by omega : 5 ≤ (i:ℤ)) bc (lim.trans ty)).2
        ((stableGap hx (by omega : 5 ≤ (i:ℤ)) bc (lim.trans tx)).1 (g i j hi hj h l e c h1 h0))
  exact ⟨move a b ha hb ta tb,move b a hb ha tb ta⟩
end Squares
