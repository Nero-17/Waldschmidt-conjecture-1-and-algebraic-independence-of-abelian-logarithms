import Q484.CrystalFull.JetLabelReduction

namespace Q484.CrystalFull
open Polynomial Q484.Crystal Q484.Height

variable {R K : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K] [DecidableEq K]

theorem jetLabelIntegralRoot (P : R[X]) (hP : IsUnit P.leadingCoeff)
    (x : K) (hx : aeval x P = 0) : ∃ a : R, algebraMap R K a = x := by
  have hi := isIntegral_leadingCoeff_smul P x hx
  rw [Algebra.smul_def] at hi
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  refine ⟨(↑(hP.unit⁻¹) : R)*y, ?_⟩
  rw [map_mul,hy,← mul_assoc,← map_mul,
    show (↑(hP.unit⁻¹) : R) * P.leadingCoeff = 1 from hP.unit.inv_val,map_one,one_mul]

theorem jetLabelOrdinate (W : WeierstrassCurve R)
    (P : (W.map (algebraMap R K)).toAffine.Point) (hp : P ≠ 0)
    (a : R) (ha : algebraMap R K a =
      affineCoords (W.map (algebraMap R K)).toAffine P false) :
    ∃ b : R, algebraMap R K b = affineCoords (W.map (algebraMap R K)).toAffine P true := by
  let q : R[X] := X^2 + (C (W.a₁*a + W.a₃)*X -
    C (a^3 + (W.a₂*a^2 + W.a₄*a + W.a₆)))
  have hq : q.Monic := by
    apply monic_X_pow_add
    compute_degree!
  apply jetLabelIntegralRoot q (hq.leadingCoeff.symm ▸ isUnit_one)
  have he := affineCoords_curve (W.map (algebraMap R K)).toAffine P hp
  rw [← ha] at he
  simp only [affineLinear, affineCubic, eval_add, eval_mul, eval_pow, eval_C, eval_X] at he
  simp only [q, map_add, map_pow, map_mul, map_sub, aeval_C, aeval_X]
  rw [← add_sub_assoc, sub_eq_zero]
  exact he

end Q484.CrystalFull

