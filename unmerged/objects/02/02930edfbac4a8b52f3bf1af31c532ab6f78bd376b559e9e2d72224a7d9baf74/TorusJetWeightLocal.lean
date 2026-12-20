import Q484.PositiveSection.ZeroJetConvolution
import Q484.AddChange.IntegerCost

namespace Q484.Mixed
open Q484.Local Q484.AddChange NumberField MvPolynomial
open scoped Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {F V Ω G : Type} [Field F] [NumberField F] [Fintype V] {d : ℕ}

theorem torus_weight_induction (W : Fin d → MvPolynomial V F)
    (k : Fin d → ℕ) (P : MvPolynomial V F → ℕ → Prop)
    (h : P 1 0) (step : ∀ i q n, P q n → P (W i * q) (n+1)) :
    P (∏ i, W i ^ k i) (∑ i, k i) := by
  suffices ∀ s : Finset (Fin d), P (∏ i ∈ s, W i ^ k i) (∑ i ∈ s, k i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    generalize k i = b
    induction b with
    | zero => simpa using ih
    | succ b hb =>
      rw [pow_succ', mul_assoc, Nat.succ_add]
      exact step i _ _ hb

theorem torus_weight_dvd (k : Fin d → ℕ) (s : Finset (Fin d)) :
    (∏ i ∈ s, (k i).factorial) ∣ (∑ i ∈ s, k i).factorial := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact dvd_trans (mul_dvd_mul_left _ ih) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

theorem torus_weight_finite (v : FinitePlace F) (W : Fin d → MvPolynomial V F)
    (k : Fin d → ℕ) (f : ℝ) (hw : ∀ i m, v ((W i).coeff m) ≤ Real.exp f) :
    ∀ m, v ((∏ i, W i ^ k i).coeff m) ≤ Real.exp (((∑ i, k i) : ℕ) * f) := by
  apply torus_weight_induction W k (fun q n => ∀ m, v (q.coeff m) ≤ Real.exp (n * f))
  · intro m
    rw [coeff_one]; split <;> simp
  intro i q n hq m
  rw [Nat.cast_succ, add_mul, one_mul, add_comm, Real.exp_add]
  conv_lhs => rw [MvPolynomial.as_sum (W i), Finset.sum_mul, coeff_sum]
  suffices ∀ s : Finset (V →₀ ℕ),
      v (∑ a ∈ s, (monomial a ((W i).coeff a) * q).coeff m) ≤ Real.exp f * Real.exp (n * f) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, map_zero]; positivity
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (map_add_le_max v _ _).trans (max_le ?_ ih)
    rw [coeff_monomial_mul']
    split
    · rw [map_mul]
      exact mul_le_mul (hw i _) (hq _) (NonnegHomClass.apply_nonneg v _) (Real.exp_pos _).le
    · rw [map_zero]
      positivity

theorem torus_weight_arch (v : InfinitePlace F) (W : Fin d → MvPolynomial V F)
    (k : Fin d → ℕ) (a : ℝ) (D : ℕ) (hd : ∀ i, (W i).totalDegree ≤ D)
    (hw : ∀ i m, ‖v.embedding ((W i).coeff m)‖ ≤ Real.exp a) :
    let b := a + Real.log (2 * ((D : ℝ) + 1) ^ Fintype.card V)
    ∀ m, ‖v.embedding ((∏ i, W i ^ k i).coeff m)‖ ≤ Real.exp (((∑ i, k i) : ℕ) * b) := by
  intro b
  apply torus_weight_induction W k (fun q n => ∀ m, ‖v.embedding (q.coeff m)‖ ≤ Real.exp (n * b))
  · intro m
    rw [coeff_one]; split <;> simp
  intro i q n hq m
  conv_lhs => rw [MvPolynomial.as_sum (W i), Finset.sum_mul, coeff_sum, map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hc : ((W i).support.card : ℝ) ≤ 2 * ((D : ℝ) + 1) ^ Fintype.card V := by
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2))
    exact_mod_cast Q484.Tensor.joint_support_card (W i) (hd i)
  rw [Nat.cast_succ, add_mul, one_mul, add_comm, Real.exp_add,
    show Real.exp b = (2 * ((D : ℝ) + 1) ^ Fintype.card V) * Real.exp a by
      unfold b; rw [Real.exp_add, Real.exp_log (by positivity), mul_comm], mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [coeff_monomial_mul']
  split
  · rw [map_mul, norm_mul]
    exact mul_le_mul (hw i _) (hq _) (norm_nonneg _) (Real.exp_pos _).le
  · rw [map_zero, norm_zero]
    positivity

end Q484.Mixed

