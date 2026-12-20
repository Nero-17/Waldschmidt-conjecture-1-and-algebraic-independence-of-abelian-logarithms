import Q484.CrystalFull.JetDiscIntegral
namespace Q484.CrystalFull
open PowerSeries
variable {σ R F K : Type*} [CommRing R] [Field F] [CharZero F] [NormedField K] [CharZero K]

theorem jetStandard_integral (φ : F →+* K) (A B : Polynomial F)
    (h : (A^3-27*B^2).eval 0 ≠ 0)
    (ι : R →+* K) (hι : ∀ a, ‖ι a‖ ≤ 1)
    {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1) (Δ c₄ : Polynomial R)
    (hp : IsUnit (Δ.eval 0)) (he : (A^3-27*B^2).map φ = Δ.map ι)
    (hc : Polynomial.C (12:K) * A.map φ = c₄.map ι) :
    let r := jetStandardBase (σ := σ) φ A B h
    (∀ i, JetSeriesBound ρ 1 (r.w i)) ∧ JetSeriesBound ρ ‖(24:K)⁻¹‖ r.c := by
  intro r
  constructor
  · intro i
    change JetSeriesBound ρ 1 (jetDiscSeries ((A^3-27*B^2).map φ) i)
    rw [he]
    exact jetDisc_integral ι hι hr hr' Δ hp i
  have bound := jetSeries_integral ι hι hr hr' (Polynomial.aeval (X : PowerSeries R) c₄)
  rw [← jetSeries_aeval_map,← hc,map_mul,Polynomial.aeval_C] at bound
  change JetSeriesBound ρ 1 (C (12:K) * Polynomial.aeval (X : PowerSeries K) (A.map φ)) at bound
  have h' := jetSeries_scale _ (24:K)⁻¹ bound
  rw [one_mul,mul_comm (C (12:K)),mul_assoc,← map_mul,
    show (12:K) * (24:K)⁻¹ = (2:K)⁻¹ by norm_num] at h'
  exact h'

end Q484.CrystalFull
