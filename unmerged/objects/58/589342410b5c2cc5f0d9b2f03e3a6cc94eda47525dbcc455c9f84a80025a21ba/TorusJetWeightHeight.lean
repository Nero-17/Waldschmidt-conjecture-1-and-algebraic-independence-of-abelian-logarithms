import Q484.MixedFull.TorusJetWeightLocal

namespace Q484.Mixed
open Q484.Local Q484.AddChange NumberField MvPolynomial
open scoped Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {F V Ω G : Type} [Field F] [NumberField F] [Fintype V] {d : ℕ}

private theorem weight_cost (s : Finset (FinitePlace F)) (f : FinitePlace F → ℝ)
    (a : InfinitePlace F → ℝ) (b : ℝ) (J : ℕ) :
    coefficientCost s (fun v => J * f v) (fun v => J * (a v + b)) =
      J * (coefficientCost s f a + b) := by
  induction J with
  | zero => simp [coefficientCost]
  | succ J ih =>
    have he : coefficientCost s f (fun v => a v + b) = coefficientCost s f a + b := by
      simp only [coefficientCost, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        infinite_weight_normalized, one_mul, add_assoc]
    simp only [Nat.cast_succ, add_mul, one_mul, coefficientCost_add, ih, he]

theorem torusJetWeight_joint (W : Ω → G → Fin d → MvPolynomial V F)
    (J D : ℕ) (H : ℝ) (hd : ∀ u y i, (W u y i).totalDegree ≤ D)
    (hW : jointEnvelope (K := F) (fun z => ∃ u y i m, (W u y i).coeff m = z) H) :
    jointEnvelope (K := F) (fun z => ∃ u y, ∃ k : Fin d → ℕ, (∑ i, k i) ≤ J ∧
      ∃ m, (∏ i, (W u y i ^ k i * C (((k i).factorial : F)⁻¹))).coeff m = z)
      (J * (H + Real.log (2 * ((D : ℝ) + 1) ^ Fintype.card V)) + Real.log (J.factorial : ℝ)) := by
  obtain ⟨f,a,hf,ha,cf,ca,cc⟩ := hW
  let b := Real.log (2 * ((D : ℝ) + 1) ^ Fintype.card V)
  have hb : 0 ≤ b := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (by simp)))
  have he (u : Ω) (y : G) (k : Fin d → ℕ) (m : V →₀ ℕ) :
      (∏ i, (W u y i ^ k i * C (((k i).factorial : F)⁻¹))).coeff m =
      (((∏ i, (k i).factorial : ℕ) : F)⁻¹) * (∏ i, W u y i ^ k i).coeff m := by
    rw [Finset.prod_mul_distrib, ← map_prod, mul_comm, coeff_C_mul, Nat.cast_prod, Finset.prod_inv_distrib]
  refine ⟨fun v => J * f v + Real.log ((v (J.factorial : F))⁻¹),
    fun v => J * (a v + b) + 0,
    fun v => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hf v)) (integerLog_nonneg _ v),
    fun v => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (ha v) hb)) le_rfl, ?_, ?_, ?_⟩
  · rintro v _ ⟨u,y,k,hk,m,rfl⟩
    have hp : 0 < v (J.factorial : F) := v.val.pos (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero J))
    have hv : v (J.factorial : F) ≤ v ((∏ i, (k i).factorial : ℕ) : F) := by
      obtain ⟨t,ht⟩ := dvd_trans (torus_weight_dvd k Finset.univ) (Nat.factorial_dvd_factorial hk)
      rw [ht, Nat.cast_mul, map_mul]
      exact mul_le_of_le_one_right (v.val.nonneg _)
        ((show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_natCast_le_one
          (by simp) (map_one v))
    rw [he, map_mul, map_inv₀, Real.exp_add, Real.exp_log (inv_pos.mpr hp), mul_comm]
    refine mul_le_mul ?_ (inv_anti₀ hp hv) (by exact inv_nonneg.mpr (v.val.nonneg _)) (Real.exp_pos _).le
    exact (torus_weight_finite v (W u y) k (f v) (fun i n => cf v _ ⟨u,y,i,n,rfl⟩) m).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (hf v)))
  · rintro v _ ⟨u,y,k,hk,m,rfl⟩
    rw [he, map_mul, norm_mul, map_inv₀, norm_inv, map_natCast, Complex.norm_natCast]
    simp only [add_zero]
    have hp : 1 ≤ (↑(∏ i, (k i).factorial : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ (∏ i, (k i).factorial : ℕ) from
        Finset.prod_pos fun i _ => Nat.factorial_pos _)
    refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hp)).trans ?_
    exact (torus_weight_arch v (W u y) k (a v) D (hd u y)
      (fun i n => ca v _ ⟨u,y,i,n,rfl⟩) m).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (add_nonneg (ha v) hb)))
  · intro s
    rw [coefficientCost_add, weight_cost]
    refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add (cc s) le_rfl) (Nat.cast_nonneg _)) ?_
    simpa [coefficientCost] using integerCost_le J.factorial (Nat.factorial_pos _) s

#print axioms torusJetWeight_joint
end Q484.Mixed

