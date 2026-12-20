import Q484.MixedFull.CorrectedArch
import Q484.MixedFull.TorusJetWeightLocal
namespace Q484.Mixed
open MvPolynomial
open scoped Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {I T F V : Type} [Fintype V] [Fintype I] [Fintype T] [Field F] [NumberField F]
    {d : ℕ}

theorem weightProductArch (σ : F →+* ℂ) (W : Fin d → MvPolynomial V F)
    {B : ℝ} (hb : 1 ≤ B) (hd : ∀ i, (W i).totalDegree ≤ 1)
    (hw : ∀ i m, ‖σ ((W i).coeff m)‖ ≤ B)
    (J : ℕ) (k : Fin d → ℕ) (hk : (∑ i, k i) ≤ J) (m : V →₀ ℕ) :
    ‖σ ((∏ i, (W i ^ k i * C (((k i).factorial : F)⁻¹))).coeff m)‖ ≤
      (2 ^ Fintype.card V * B) ^ J := by
  have hz : 1 ≤ (↑(∏ i, (k i).factorial : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ (∏ i, (k i).factorial : ℕ) from
      Finset.prod_pos fun i _ => Nat.factorial_pos _)
  have he : (∏ i, (W i ^ k i * C (((k i).factorial : F)⁻¹))).coeff m =
      (((∏ i, (k i).factorial : ℕ) : F)⁻¹) * (∏ i, W i ^ k i).coeff m := by
    rw [Finset.prod_mul_distrib, ← map_prod, mul_comm, coeff_C_mul, Nat.cast_prod, Finset.prod_inv_distrib]
  rw [he, map_mul, norm_mul, map_inv₀, norm_inv, map_natCast, Complex.norm_natCast]
  refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hz)).trans ?_
  refine le_trans ?_ (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hb) hk)
  suffices ∀ n, ‖σ ((∏ i, W i ^ k i).coeff n)‖ ≤
      (2 ^ Fintype.card V * B) ^ (∑ i, k i) from this m
  apply torus_weight_induction W k (fun q n => ∀ m, ‖σ (q.coeff m)‖ ≤ (2 ^ Fintype.card V * B) ^ n)
  · intro n
    rw [coeff_one]; split <;> simp
  intro i q n hq l
  rw [pow_succ', mul_assoc]
  simpa only [Nat.cast_one, one_add_one_eq_two] using productCoeffArch σ (W i) q (hd i) (hw i) hq l

end Q484.Mixed

