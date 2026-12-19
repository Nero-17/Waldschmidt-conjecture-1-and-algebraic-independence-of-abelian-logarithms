import Q484.SingleCrystal.ChainPolyUniform
import Q484.SingleCrystal.ChainAddSubMapBase
import Mathlib.NumberTheory.Height.EllipticCurve

open Height WeierstrassCurve MvPolynomial Module Q484.JointCrystal
namespace Q484.HeightFull
variable {K : Type} [Field K] [NumberField K]

theorem chainAddSubHeight (W : WeierstrassCurve.Affine K) [W.IsElliptic] :
    ∃ B : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] (x : Fin 3 → F),
      |logHeight (fun i ↦ (addSubMap (W.baseChange F) i).eval x) - 2 * logHeight x|
        ≤ B * finrank ℚ F := by
  obtain ⟨A, hA⟩ := chainPolyUniform (addSubMap W)
  obtain ⟨D, hD⟩ := chainPolyUniform (fun ij => C (↑W.Δ'⁻¹ : K) * addSubMapCoeff W ij)
  refine ⟨max A (Real.log (Nat.card (Fin 3)) + D), ?_⟩
  intro F _ _ _ x
  letI : (W.baseChange F).IsElliptic := inferInstanceAs (W.map (algebraMap K F)).IsElliptic
  specialize hA F
  specialize hD F
  simp only [← chainAddSubMapBase W F] at hA
  simp only [← chainAddSubCoeffBase W F] at hD
  have h₁ := logHeight_eval_le (isHomogeneous_addSubMap (W.baseChange F)) x
  have h₂ := logHeight_eval_ge (N := 2)
    (fun ij ↦ (isHomogeneous_addSubMapCoeff (W.baseChange F) ij).C_mul ↑(W.baseChange F).Δ'⁻¹)
    _ (addSubMapCoeff_condition (W.baseChange F) x)
  rw [Real.log_mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) (by exact (zero_lt_one.trans_le (le_max_right _ _)).ne'),
    Real.log_pow, NumberField.totalWeight_eq_finrank] at h₂
  simp only [Nat.cast_ofNat] at h₁ h₂
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · exact (sub_le_iff_le_add.mpr h₁).trans (hA.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    rw [add_mul, mul_comm (Real.log _)]
    have aux {u y a b d : ℝ} (h : -(a + b) + u ≤ y) (k : b ≤ d) :
        u - y ≤ a + d := by linarith
    exact aux h₂ hD

#print axioms chainAddSubHeight
end Q484.HeightFull
