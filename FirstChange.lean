import Ternary

/-! Locating the first discrepancy of Corollary 7.1. Heap arguments are
    in slack coordinates, so the stone count is one larger. -/
namespace Audit.Digit
variable {g : Game} {c h t x : ℕ}

/-- Every move of the original game remains available. -/
theorem keepOriginal {C : ℕ → Prop} (rules : Added g C) {v : ℕ}
    (w : original.Force (color 3 2 6) x v) : g.Force (color 3 2 6) x v := by
  obtain ⟨k,d,n,r,e,z⟩ := w
  exact ⟨k,d,n,(rules k d).mpr (.inl r),e,z⟩

/-- The original rule still supplies every smaller proposed value. -/
theorem oldLower {C : ℕ → Prop} (rules : Added g C) (x v : ℕ) (l : v < color 3 2 6 x) :
    g.Force (color 3 2 6) x v :=
  keepOriginal rules ((Game.moverUnique.mpr originalEq).lower _ _ l)

/-- At lesser heights the carry reduces to one. -/
theorem lowerSafe (lt : t < h) : ¬ Clash 3 2 (2*3^h+1) t := by
  have dvd : 3^(t+1) ∣ 2*3^h := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 lt) 2
  have e : 1 < 3^(t+1) := by
    rw [Nat.pow_succ]; have := Nat.pow_pos (by decide : 0 < 3) (n:=t); omega
  apply (thinResidue (by decide : 3 ≤ 3)).mpr
  rw [← Nat.mod_add_mod,Nat.mod_eq_zero_of_dvd dvd,Nat.zero_add,Nat.mod_eq_of_lt e]
  omega

/-- Parent and child indices locate the first possible collision. -/
theorem indexBound {i j : ℕ} (si : SumOf (fun a => run 3 a = t) 2 i)
    (idx : j = i+(2*3^h+1)) (parent : run 3 j = t) :
    3*3^h+rep 3 h ≤ j := by
  have b : 2 ≤ 3 := by decide
  have d := (runEq b).mp parent
  have top := (extremes b t).2.2 _ d
  have low := (sumBounds (l:=rep 3 t) (u:=i) si (by
    intro y l e
    have m := (extremes b t).2.2 _ ((runEq b).mp e)
    exact ⟨Nat.le_trans m (Nat.mod_le _ _),l⟩)).1
  have id := repId b h
  have e : 2*rep 3 h+1 = 3^h := id
  rcases Nat.lt_trichotomy t h with lt|eq|gt
  · obtain ⟨y,w,m⟩ := reduceRun b si
    exact False.elim (lowerSafe lt ⟨y,w,by rw [Nat.add_mod_eq_add_mod_right _ m,← idx]; exact d⟩)
  · rw [eq] at low top
    have hi : 3^(h+1) ≤ j := by rw [Nat.pow_succ]; omega
    have v := Nat.div_pos hi (Nat.pow_pos (by decide : 0 < 3))
    have l := Nat.mul_le_mul_left (3^(h+1)) v
    rw [Nat.mul_one] at l
    have de := Nat.div_add_mod j (3^(h+1))
    have p : 3^(h+1) = 3*3^h := by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  · have z : 2*rep 3 t+1 = 3^t := repId b t
    have v := Nat.pow_le_pow_right (by decide : 0 < 3) (show h+1 ≤ t from gt)
    rw [Nat.pow_succ] at v; omega

/-- No new rule can force the proposed color before the critical heap. -/
theorem beforeChange (rules : Added g (fun d => d = c))
    (bad : c = 12*3^h+2 ∨ c = 12*3^h+3) (l : x < 21*3^h-1) :
    ¬g.Force (color 3 2 6) x (color 3 2 6 x) := by
  obtain ⟨s,gap,z⟩ := addedGap rules (by intro d e; change d = c at e; omega)
  by_cases zero : x%6 < 2
  · have f := (zeroIff gap 3).mpr z x
    rw [s] at f
    rw [colorZero.mpr zero,f]; omega
  let t := run 3 (x/6)
  have col : color 3 2 6 x = t+1 := colorPos.mpr ⟨by omega,rfl⟩
  rintro ⟨k,d,n,w,eq,si⟩
  rcases (rules _ _).mp w with old|⟨e,f⟩
  · exact (Game.moverUnique.mpr originalEq).missing x ⟨k,d,n,old,eq,si⟩
  change d = c at f
  subst k d
  rw [col] at si
  obtain ⟨i,p,sum,de,v⟩ := extractCarry (by omega : x%6 < 6) si
    (by omega : x/6*6+x%6 = c+n)
  have carry : p = 2*3^h+1 := (binaryCarry (c:=c) (by omega) p).mp ⟨x%6,by omega,by omega,v⟩
  rw [carry] at de
  have u := indexBound sum de (rfl : run 3 (x/6) = t)
  have id : 2*rep 3 h+1 = 3^h := repId (by decide : 2 ≤ 3) h
  omega

/-- The first position of the predicted block realizes a forbidden split. -/
theorem atChange (rules : Added g (fun d => d = c))
    (bad : c = 12*3^h+2 ∨ c = 12*3^h+3) :
    color 3 2 6 (21*3^h-1) = h+1 ∧ g.Force (color 3 2 6) (21*3^h-1) (h+1) := by
  have hb : 2 ≤ 3 := by decide
  have id : 2*rep 3 h+1 = 3^h := repId hb h
  let j := 3*3^h+rep 3 h
  let p := 2*3^h+1
  have de : 21*3^h-1 = j*6+2 := by unfold j; omega
  have parent : run 3 j = h := by
    have l := repLt hb h
    rw [runEq hb,show j = rep 3 h+3^(h+1) by unfold j; rw [Nat.pow_succ]; omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; omega)]
    exact (extremes hb _).1
  have sum : SumOf (D 3 h) 2 (j-p) :=
    (sumsetDigits hb (by decide) _ _).mpr (by unfold j p; omega)
  have v : J 2 6 2 c (p*6+2) :=
    binaryBlock (u:=2*3^h) (by omega) (by decide) (by decide)
  have w : SumOf (fun i => run 3 i = h) 2 (j-p) := monoSum sum fun _ _ => wordRun hb
  obtain ⟨n,e,a⟩ := realize (by decide : 2 < 6) v w
  rw [Nat.sub_add_cancel (by unfold j p; omega : p ≤ j)] at e
  rw [de]
  obtain ⟨d,m⟩ := block (by decide : 2 < 6) j
  exact ⟨colorPos.mpr (by rw [d,m,parent]; simp),
    2,c,n,(rules _ _).mpr (.inr ⟨rfl,rfl⟩),e,partsExist.mpr ⟨_,a⟩⟩

/-- Corollary 7.1. The first increase is at precisely 21·3^h stones. -/
theorem firstChange (rules : Added g (fun d => d = c))
    (bad : c = 12*3^h+2 ∨ c = 12*3^h+3) :
    (∀ x, x < 21*3^h-1 → g.mover x = original.mover x) ∧
    original.mover (21*3^h-1) = h+1 ∧ original.mover (21*3^h-1) < g.mover (21*3^h-1) := by
  have same := Game.prefixMex (g:=g) (F:=color 3 2 6) (21*3^h-1)
    (fun _ l => beforeChange rules bad l) (fun i _ => oldLower rules i)
  obtain ⟨eq,w⟩ := atChange rules bad
  rw [originalEq]
  refine ⟨same,eq,?_⟩
  by_contra hn
  apply g.moverLaw.missing _
  apply g.forceCongr (fun i hi => (same i hi).symm)
  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt hn) with e|e
  · rwa [e,eq]
  exact oldLower rules _ _ e

end Audit.Digit
