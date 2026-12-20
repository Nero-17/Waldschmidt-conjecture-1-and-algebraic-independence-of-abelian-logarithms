import Q484.HeightFull.ChosenTotalIndex
import Q484.HeightFull.ChosenGeneratorField

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal MvPolynomial
noncomputable section
variable {I F : Type} [Field F] (J : Type) (j : I) (u : PowerSeries F)

def psiScalarUnit : ChosenTotalSeries I J (ChosenGenerator I J) F :=
  PowerSeries.rescale (X (.inl (.inl (j,0)))) (PowerSeries.map (C.comp C) u)

theorem psiScalarUnit_coeff (n : ℕ) :
    PowerSeries.coeff n (psiScalarUnit J j u) =
      X (.inl (.inl (j,0))) ^ n * C (C (PowerSeries.coeff n u)) := by
  rw [psiScalarUnit, PowerSeries.coeff_rescale, PowerSeries.coeff_map]
  rfl

theorem psiScalarUnit_homogeneous (n : ℕ) :
    (PowerSeries.coeff n (psiScalarUnit J j u)).IsHomogeneous n := by
  rw [psiScalarUnit_coeff]
  have hx := isHomogeneous_X (MvPolynomial (ChosenGenerator I J) F)
    (.inl (.inl (j,0)) : MarkParam I J)
  simpa only [mul_one, one_mul, add_zero] using
    (hx.pow n).mul (isHomogeneous_C (MarkParam I J)
      (C (PowerSeries.coeff n u) : MvPolynomial (ChosenGenerator I J) F))

theorem psiScalarUnit_one (hu : PowerSeries.constantCoeff u = 1) :
    PowerSeries.constantCoeff (psiScalarUnit J j u) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, psiScalarUnit_coeff,
    PowerSeries.coeff_zero_eq_constantCoeff, hu, pow_zero, one_mul, map_one, map_one]

theorem psiScalarUnit_mul_inv (hu : PowerSeries.constantCoeff u = 1) :
    psiScalarUnit J j u * psiScalarUnit J j u⁻¹ = 1 := by
  unfold psiScalarUnit
  rw [← map_mul, ← map_mul, PowerSeries.mul_inv_cancel u (hu.trans_ne one_ne_zero), map_one, map_one]

theorem psiScalarUnit_inv_one (hu : PowerSeries.constantCoeff u = 1) :
    PowerSeries.constantCoeff (psiScalarUnit J j u⁻¹) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (psiScalarUnit_mul_inv J j u hu)
  rwa [map_mul, psiScalarUnit_one J j u hu, one_mul, map_one] at h

#print axioms psiScalarUnit_homogeneous
#print axioms psiScalarUnit_mul_inv
#print axioms psiScalarUnit_inv_one
end
end Q484.Signed.Direct
