import Q484.CrystalFull.JetFrameNorm
import Q484.CrystalFull.JetHeight
import Q484.SignedFull.DirectPsiRowIntegral
namespace Q484.JointCrystal
open Q484.CrystalFull MvPolynomial
variable {I F K : Type} [Field F] [NormedField K] [CharZero K] [IsUltrametricDist K]

theorem manyPairTaylorGauss (φ : F →+* K) {p b : ℕ}
    (hp : p.Prime) (hnorm : ‖(p : K)‖ = (p : ℝ)⁻¹) (hb : 0 < b)
    (f : MvPolynomial I F)
    (hf : C (b:F) * f ∈ jetIntegral _ (integralClosure ℤ F).toSubring) :
    jetGaussNorm φ f ≤ (b:ℝ) := by
  classical
  unfold jetGaussNorm
  apply Finset.sup'_le
  intro i _
  have hi : IsIntegral ℤ ((C (b:F)*f).coeff i) := hf i
  have ht := Q484.Quant.integral_norm_le_one (IsIntegral.map φ.toIntAlgHom hi)
  change ‖φ ((C (b:F)*f).coeff i)‖ ≤ 1 at ht
  rw [coeff_C_mul,map_mul,map_natCast,norm_mul] at ht
  have hpos : 0 < ‖(b:K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hb.ne')
  refine le_trans ?_ (Q484.Signed.Direct.psiRowNat hp hnorm b hb)
  rw [← one_div,le_div_iff₀ hpos,mul_comm]
  exact ht

theorem manyPairTaylorGaussScale {p b : ℕ}
    (hp : p.Prime) (hnorm : ‖(p : K)‖ = (p : ℝ)⁻¹) (hb : 0 < b)
    {P R s : ℝ} (hr : 4 ≤ R) (hP : 0 ≤ P) (hlog : Real.log b ≤ 2*(P*R^s)) :
    0 ≤ (b:ℝ) ∧ Real.logb 2 (max 1 (b:ℝ)) ≤ P*R^(s+1) ∧
      ∀ (φ : F →+* K) (f : MvPolynomial I F),
        C (b:F) * f ∈ jetIntegral _ (integralClosure ℤ F).toSubring →
        jetGaussNorm φ f ≤ (b:ℝ) := by
  refine ⟨by positivity,?_,fun φ f hf => manyPairTaylorGauss φ hp hnorm hb f hf⟩
  have hr₀ : 0 < R := by linarith
  rw [max_eq_right (by exact_mod_cast hb : (1:ℝ) ≤ b),Real.logb,div_le_iff₀
    (Real.log_pos (by norm_num : (1:ℝ)<2)),Real.rpow_add hr₀,Real.rpow_one,← mul_assoc]
  have h₂ : (1:ℝ)/2 ≤ Real.log 2 := by
    have hh := Real.log_two_gt_d9
    linarith
  calc
    _ ≤ _ := hlog
    _ = (P*R^s) * 2 := by ring
    _ ≤ _ := by
      rw [mul_assoc (P*R^s)]
      have h := mul_le_mul hr h₂ (by norm_num) hr₀.le
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
#print axioms manyPairTaylorGauss
#print axioms manyPairTaylorGaussScale
end Q484.JointCrystal
