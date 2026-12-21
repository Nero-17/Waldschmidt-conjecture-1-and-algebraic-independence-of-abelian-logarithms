import JQGeoIdealMultiplier
open NumberField Q484.Local Module
open scoped Classical
namespace Q484.Refs25

variable {K : Type} [Field K] [NumberField K]

theorem ideal_norm_ratio_clear (A B D : Ideal (𝓞 K))
    (hd : 0 < (Ideal.absNorm D : ℝ)) :
    (Ideal.absNorm (D * A) : ℝ) / Ideal.absNorm (D * B) =
      (Ideal.absNorm A : ℝ) / Ideal.absNorm B := by
  rw [map_mul, map_mul, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hd.ne']

theorem ballThreshold_clear_iff (A B D : Ideal (𝓞 K))
    (hd : 0 < (Ideal.absNorm D : ℝ)) (r : InfinitePlace K → ℝ) :
    (Real.log (((Ideal.absNorm (D * A) : ℝ) / Ideal.absNorm (D * B)) ^
        (finrank ℚ K : ℝ)⁻¹) + ballThreshold K ≤
      ∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.log (r w)) ↔
    (Real.log (((Ideal.absNorm A : ℝ) / Ideal.absNorm B) ^
        (finrank ℚ K : ℝ)⁻¹) + ballThreshold K ≤
      ∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.log (r w)) := by
  rw [ideal_norm_ratio_clear A B D hd]

#print axioms ballThreshold_clear_iff
end Q484.Refs25
