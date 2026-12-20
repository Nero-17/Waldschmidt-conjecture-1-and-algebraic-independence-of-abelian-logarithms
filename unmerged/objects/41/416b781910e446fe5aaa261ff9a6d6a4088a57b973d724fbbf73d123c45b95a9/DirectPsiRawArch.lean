import Q484.Local.WeightedLetterIdentity
import Q484.Smooth.SimplexMass
namespace Q484.Signed.Direct
open Q484.Local Q484.Smooth Q484.Readout MvPolynomial NumberField
open scoped Classical NumberField
attribute [local instance] Q484.Readout.jetAntidiagonal
noncomputable section
variable {F V : Type} [Field F] {d J D : ℕ}
set_option maxHeartbeats 2000000

private def rawMass (σ : F →+* ℂ) (r : ℝ) (k : Fin d → ℕ) (a : (Fin d → ℕ) → F) :=
  ∑ j ∈ Finset.Iic k, ‖σ (a j)‖ * r^(∑ t, j t)

private theorem rawMul (σ : F →+* ℂ) {r : ℝ} (hr : 0 ≤ r) (k : Fin d → ℕ)
    (a b : (Fin d → ℕ) → F) :
    rawMass σ r k (jetConvolution a b) ≤ rawMass σ r k a * rawMass σ r k b := by
  let w := fun p : (Fin d → ℕ) × (Fin d → ℕ) =>
    (‖σ (a p.1)‖ * r^(∑ t,p.1 t)) * (‖σ (b p.2)‖ * r^(∑ t,p.2 t))
  have dis : Set.PairwiseDisjoint (↑(Finset.Iic k) : Set (Fin d → ℕ))
      Finset.HasAntidiagonal.antidiagonal := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun p hi hj => hij
      ((Finset.HasAntidiagonal.mem_antidiagonal.mp hi).symm.trans
        (Finset.HasAntidiagonal.mem_antidiagonal.mp hj))
  unfold rawMass
  conv_rhs => rw [Finset.sum_mul]; simp only [Finset.mul_sum]
  refine le_trans (b := ∑ j ∈ Finset.Iic k, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, w p) ?_ ?_
  · refine Finset.sum_le_sum fun j _ => ?_
    rw [jetConvolution,map_sum]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr _)).trans ?_
    rw [Finset.sum_mul]
    refine le_of_eq (Finset.sum_congr rfl fun p hp => ?_)
    unfold w
    rw [map_mul,norm_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
    simp only [Pi.add_apply,Finset.sum_add_distrib,pow_add]
    ring
  rw [← Finset.sum_biUnion dis, ← Finset.sum_product (f:=w)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (f:=w) ?_ ?_
  · intro p hp
    obtain ⟨j,hj,he⟩ := Finset.mem_biUnion.mp hp
    have ht := (Finset.HasAntidiagonal.mem_antidiagonal.mp he).le.trans (Finset.mem_Iic.mp hj)
    exact Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr (le_self_add.trans ht),
      Finset.mem_Iic.mpr (le_add_self.trans ht)⟩
  · intro p _ _
    unfold w
    positivity

private theorem rawGeometric (k : Fin d → ℕ) :
    (∑ j ∈ Finset.Iic k, (1/2:ℝ)^(∑ t,j t)) ≤ 2^d := by
  have geo (n : ℕ) : (∑ h ∈ Finset.range n, (1/2:ℝ)^h) = 2 - 2*(1/2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have box : Finset.Iic k = Fintype.piFinset (fun i => Finset.range (k i+1)) := by
    ext b
    simp only [Finset.mem_Iic,Fintype.mem_piFinset,Finset.mem_range,Nat.lt_succ_iff]
    rfl
  rw [box]
  refine le_trans (b := ∏ t, ∑ j ∈ Finset.range (k t+1), (1/2:ℝ)^j) ?_ ?_
  · rw [Finset.prod_univ_sum]
    exact le_of_eq (Finset.sum_congr rfl fun j _ => by rw [Finset.prod_pow_eq_pow_sum])
  · have he : (2:ℝ)^d = ∏ _t : Fin d, (2:ℝ) := by simp
    rw [he]
    refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) ?_
    intro i _
    rw [geo]
    exact sub_le_self _ (by positivity)

private theorem rawLetter (σ : F →+* ℂ) (p : MvPolynomial V F)
    (a : V → (Fin d → ℕ) → F) (k : Fin d → ℕ) {r U : ℝ}
    (hr : 0 ≤ r) (hu : 1 ≤ U) (ha : ∀ i, rawMass σ r k (a i) ≤ U) :
    ‖σ (letterCoeff p a k)‖ * r^(∑ i,k i) ≤ simplexMass (MvPolynomial.map σ p) * U^p.totalDegree := by
  have pos (b : (Fin d → ℕ) → F) : 0 ≤ rawMass σ r k b :=
    Finset.sum_nonneg fun _ _ => by positivity
  have one : rawMass σ r k (fun j => if j = 0 then 1 else 0) ≤ 1 := by
    unfold rawMass
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  have pow (i : V) (n : ℕ) : rawMass σ r k (letterPower (a i) n) ≤ U^n := by
    induction n with
    | zero => rw [pow_zero]; exact one
    | succ n ih =>
      rw [pow_succ,letterPower]
      exact (rawMul σ hr k _ _).trans (mul_le_mul ih (ha i) (pos _) (pow_nonneg (zero_le_one.trans hu) _))
  have prod (m : V →₀ ℕ) (l : List V) :
      rawMass σ r k (letterProduct a m l) ≤ U^(l.map (fun i => m i)).sum := by
    induction l with
    | nil => simp only [List.map_nil,List.sum_nil,pow_zero]; exact one
    | cons i l ih =>
      rw [List.map_cons,List.sum_cons,pow_add,letterProduct]
      exact (rawMul σ hr k _ _).trans
        (mul_le_mul (pow i _) ih (pos _) (pow_nonneg (zero_le_one.trans hu) _))
  rw [letterCoeff,map_sum,simplexMass,support_map_of_injective p σ.injective]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr _)).trans ?_
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [map_mul,norm_mul,mul_assoc,coeff_map]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have ht : rawMass σ r k (letterProduct a m m.support.toList) ≤ U^(∑ i ∈ m.support,m i) := by
    simpa using prod m m.support.toList
  refine le_trans ?_ (ht.trans (pow_le_pow_right₀ hu (le_totalDegree hm)))
  exact Finset.single_le_sum (f:=fun j => ‖σ (letterProduct a m m.support.toList j)‖ * r^(∑ i,j i))
    (fun _ _ => by positivity) (Finset.mem_Iic.mpr le_rfl)

end
end Q484.Signed.Direct

namespace Q484.Signed.Direct
open Q484.Local Q484.Smooth MvPolynomial NumberField
variable {F V : Type} [Field F] {d J D : ℕ}
set_option maxHeartbeats 2000000

noncomputable def psiRawArchPrice (d D J : ℕ) (H A B : ℝ) :=
  H + D * (A + d * Real.log 2) + J * (B + Real.log 2)

theorem directPsiRawArch (σ : F →+* ℂ) (p : MvPolynomial V F)
    (a : V → (Fin d → ℕ) → F) {H A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hd : p.totalDegree ≤ D) (hp : simplexMass (MvPolynomial.map σ p) ≤ Real.exp H)
    (ha : ∀ i j, (∑ t,j t) ≤ J → ‖σ (a i j)‖ ≤ Real.exp (A + B * (∑ t,j t : ℕ)))
    (k : Fin d → ℕ) (hk : (∑ t,k t) ≤ J) :
    ‖σ (letterCoeff p a k)‖ ≤ Real.exp (psiRawArchPrice d D J H A B) := by
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  let r := Real.exp (-(B + Real.log 2))
  have hr : 0 < r := Real.exp_pos _
  have hu : 1 ≤ Real.exp (A + d * Real.log 2) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have hmass (i : V) : rawMass σ r k (a i) ≤ Real.exp (A + d * Real.log 2) := by
    rw [Real.exp_add, Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (rawGeometric k) (Real.exp_pos A).le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := (Finset.sum_le_sum (fun t _ => Finset.mem_Iic.mp hj t)).trans hk
    refine (mul_le_mul_of_nonneg_right (ha i j hj') (pow_nonneg hr.le _)).trans_eq ?_
    unfold r
    rw [← Real.exp_nat_mul, ← Real.exp_add,
      show (1/2:ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2),one_div],
      ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have h := (rawLetter σ p a k hr.le hu hmass).trans
    (mul_le_mul hp (pow_le_pow_right₀ hu hd) (by positivity) (Real.exp_pos H).le)
  apply le_of_mul_le_mul_right _ (pow_pos hr (∑ t,k t))
  refine h.trans ?_
  unfold psiRawArchPrice r
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk : ((∑ t,k t : ℕ):ℝ) ≤ J)
    (add_nonneg hB hl)
  linarith

#print axioms directPsiRawArch
end Q484.Signed.Direct

namespace Q484.Signed.Direct
open Q484.Local Q484.Smooth MvPolynomial NumberField

theorem directPsiRawArchRows {F V S I : Type} [Field F] [NumberField F] {d J D : ℕ}
    (p : S → MvPolynomial V F) (raw : I → V → (Fin d → ℕ) → F)
    (bad : InfinitePlace F → Finset I)
    (H : ℝ) (A B : I → InfinitePlace F → ℝ) (A' B' : InfinitePlace F → ℝ)
    (hA : ∀ y v, 0 ≤ A y v) (hB : ∀ y v, 0 ≤ B y v)
    (hA' : ∀ v, 0 ≤ A' v) (hB' : ∀ v, 0 ≤ B' v)
    (hd : ∀ u, (p u).totalDegree ≤ D)
    (hp : ∀ (v : InfinitePlace F) u, simplexMass (MvPolynomial.map v.embedding (p u)) ≤ Real.exp H)
    (ha : ∀ (v : InfinitePlace F) y i j, (∑ t,j t) ≤ J →
      ‖v.embedding (raw y i j)‖ ≤ Real.exp (A y v + B y v * (∑ t,j t : ℕ)))
    (hg : ∀ (v : InfinitePlace F) y, y ∉ bad v → ∀ i j, (∑ t,j t) ≤ J →
      ‖v.embedding (raw y i j)‖ ≤ Real.exp (A' v + B' v * (∑ t,j t : ℕ))) :
    let a := fun u y k (_ : Unit) => letterCoeff (p u) (raw y) k
    (∀ (v : InfinitePlace F) u y k, (∑ t,k t) ≤ J → ∀ m,
      ‖v.embedding (a u y k m)‖ ≤ Real.exp (psiRawArchPrice d D J H (A y v) (B y v))) ∧
    (∀ (v : InfinitePlace F) u y, y ∉ bad v → ∀ k, (∑ t,k t) ≤ J → ∀ m,
      ‖v.embedding (a u y k m)‖ ≤ Real.exp (psiRawArchPrice d D J H (A' v) (B' v))) := by
  exact ⟨fun v u y k hk _ => directPsiRawArch v.embedding (p u) (raw y)
      (hA y v) (hB y v) (hd u) (hp v u) (ha v y) k hk,
    fun v u y hy k hk _ => directPsiRawArch v.embedding (p u) (raw y)
      (hA' v) (hB' v) (hd u) (hp v u) (hg v y hy) k hk⟩

theorem psiRawArchPrice_nonneg (d D J : ℕ) {H A B : ℝ}
    (hH : 0 ≤ H) (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ psiRawArchPrice d D J H A B := by
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold psiRawArchPrice
  positivity

#print axioms directPsiRawArchRows
end Q484.Signed.Direct
