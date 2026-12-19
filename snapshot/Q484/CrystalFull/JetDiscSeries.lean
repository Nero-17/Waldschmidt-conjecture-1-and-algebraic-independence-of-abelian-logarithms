import Q484.CrystalFull.JetBaseMap
namespace Q484.CrystalFull
open MvPowerSeries
variable {σ F K : Type*} [Field F] [CharZero F] [NormedField K] [CharZero K]

noncomputable def jetDiscSeries (Δ : Polynomial K) : Bool → PowerSeries K
  | false => PowerSeries.X
  | true => (Polynomial.aeval (PowerSeries.X : PowerSeries K) Δ)⁻¹

theorem jetDisc_product (Δ : Polynomial K) (h : Δ.eval 0 ≠ 0) :
    Polynomial.aeval (jetDiscSeries Δ false) Δ * jetDiscSeries Δ true = 1 := by
  apply PowerSeries.mul_inv_cancel
  have e := congrArg constantCoeff (jetBase_delta (σ := Unit) Δ)
  have hc : constantCoeff (Polynomial.aeval (X none : MvPowerSeries (Option Unit) K) Δ) =
      Δ.eval 0 := by
    simpa [coeff_zero_eq_constantCoeff] using jetCentralDelta (σ := Unit) Δ 0 rfl
  rw [hc,← coeff_zero_eq_constantCoeff_apply] at e
  have hz := jetULift_coeff (σ := Unit) (Polynomial.aeval (PowerSeries.X : PowerSeries K) Δ) 0
  rw [Finsupp.single_zero,PowerSeries.coeff_zero_eq_constantCoeff] at hz
  exact (hz.symm.trans e).symm ▸ h

theorem jetDisc_inv (Δ : Polynomial K) (h : Δ.eval 0 ≠ 0) :
    jetULift (σ := σ) (jetDiscSeries Δ true) =
    (Polynomial.aeval (X none : MvPowerSeries (Option σ) K) Δ)⁻¹ := by
  have hc : constantCoeff (Polynomial.aeval (X none : MvPowerSeries (Option σ) K) Δ) =
      Δ.eval 0 := by
    simpa [coeff_zero_eq_constantCoeff] using jetCentralDelta (σ := σ) Δ 0 rfl
  have he := congrArg (jetULift (σ := σ)) (jetDisc_product Δ h)
  change jetULift (σ := σ) (Polynomial.aeval (PowerSeries.X : PowerSeries K) Δ *
    jetDiscSeries Δ true) = jetULift 1 at he
  rw [map_mul,jetBase_delta,map_one] at he
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one he)
    (he.trans (MvPowerSeries.mul_inv_cancel _ (by rw [hc]; exact h)).symm)

theorem jetDisc_derivative (φ : F →+* K) (Δ : Polynomial F) (h : (Δ.map φ).eval 0 ≠ 0) :
    pderiv none (jetULift (σ := σ) (jetDiscSeries (Δ.map φ) true)) =
      jetEval φ (jetULift ∘ jetDiscSeries (Δ.map φ)) (baseReciprocal Δ) := by
  rw [jetEval_map,jetBase_mapReciprocal]
  refine baseReciprocal_flow (jetULift (σ := σ) ∘ jetDiscSeries (Δ.map φ)) (Δ.map φ) ?_ ?_
  · change pderiv none (jetULift (σ := σ) PowerSeries.X) = 1
    rw [jetULift_X,pderiv_X_self]
  · have e := congrArg (jetULift (σ := σ)) (jetDisc_product _ h)
    change jetULift (σ := σ) (Polynomial.aeval (PowerSeries.X : PowerSeries K) (Δ.map φ) *
      jetDiscSeries (Δ.map φ) true) = jetULift 1 at e
    rw [map_mul,jetBase_delta,map_one] at e
    change Polynomial.aeval (jetULift (σ := σ) PowerSeries.X) _ * _ = 1
    rw [jetULift_X]
    exact e

end Q484.CrystalFull
