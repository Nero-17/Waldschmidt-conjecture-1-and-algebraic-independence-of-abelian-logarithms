import Q484.SignedFull.ScalarContract

namespace Q484.HeightGrid
open Q484.Crystal Q484.Height Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial Matrix
noncomputable section
variable {I J F : Type} [Field F] [CharZero F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (D : MvPolynomial (MarkParam I J) F)

theorem shearScalar {R : Type} [CommRing R] (z : MarkParam I J → R) (v : Col I J → R) :
    (shearMatrix row col z *ᵥ v) .scalar = v .scalar := by
  rw [shearMatrix, LinearMap.toMatrix'_mulVec]
  change cross row col z Finset.univ v .scalar + shift z .scalar * v .scalar = _
  simp [cross, shift]

theorem adjugateScalar {R : Type} [CommRing R] (z : MarkParam I J → R) (v : Col I J → R) :
    ((shearMatrix row col z).adjugate *ᵥ v) .scalar = v .scalar := by
  rw [← shearScalar row col z ((shearMatrix row col z).adjugate *ᵥ v),
    mulVec_mulVec, mul_adjugate, shear_det, one_smul, one_mulVec]

theorem scalarContractFactor :
    contract row col r f a (chartWords r id D 0) =
      D * (1 - MvPolynomial.map (algebraMap ℚ F) (rename Sum.inl f) *
        C ((algebraMap ℚ F (aeval (fun i => (a i : ℚ)) f))⁻¹)) := by
  unfold contract
  rw [Finset.sum_eq_single_of_mem (fun _ => .scalar) (Finset.mem_univ _)]
  · simp only [scalarChartWords, if_true, coefficients, markedJet, shearPoly,
      adjugateScalar, shearScalar, direction, rawFrame, Matrix.det_one, map_one, Finset.prod_const_one,
      mul_one, map_sub, map_mul, map_C, map_inv₀, aeval_rename]
    <;> rfl
  · intro w _ hw
    simp [scalarChartWords, hw]

#print axioms scalarContractFactor
end
end Q484.HeightGrid

