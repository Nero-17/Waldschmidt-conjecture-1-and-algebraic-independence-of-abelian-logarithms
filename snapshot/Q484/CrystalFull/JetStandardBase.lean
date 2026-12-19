import Q484.CrystalFull.JetDiscSeries

namespace Q484.CrystalFull
open MvPowerSeries
variable {σ F K : Type*} [Field F] [CharZero F] [NormedField K] [CharZero K]

noncomputable def jetStandardBase (φ : F →+* K) (A B : Polynomial F)
    (h : (A^3-27*B^2).eval 0 ≠ 0) : JetBaseData σ F K φ (A^3-27*B^2) := by
  let Δ := A^3-27*B^2
  let w := jetDiscSeries (Δ.map φ)
  have hd : (Δ.map φ).eval 0 ≠ 0 := by
    have e : (Δ.map φ).eval 0 = φ (Δ.eval 0) := by
      simpa using (Polynomial.eval_map_apply φ Δ (0:F))
    rw [e]
    exact (map_ne_zero φ).mpr h
  let val : MvPolynomial Bool K →ₐ[K] PowerSeries K := MvPolynomial.aeval w
  let α := val (baseAlpha (A.map φ) (B.map φ))
  let β := val (baseBeta (A.map φ) (B.map φ))
  let c := Polynomial.aeval (PowerSeries.X : PowerSeries K) (A.map φ) *
    PowerSeries.C (2:K)⁻¹
  have scalar (n : K) (hn : n ≠ 0) :
      PowerSeries.C n * PowerSeries.C n⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ hn,map_one]
  have two : 2 * PowerSeries.C (2:K)⁻¹ = 1 := by
    simpa only [map_ofNat] using scalar 2 (by norm_num)
  have six : 6 * PowerSeries.C (6:K)⁻¹ = 1 := by
    simpa only [map_ofNat] using scalar 6 (by norm_num)
  have ha : jetEval φ (jetULift (σ := σ) ∘ w) (baseAlpha A B) = jetULift α := by
    rw [jetEval_map,jetBase_mapAlpha,jetBase_lift]
  have hb : jetEval φ (jetULift (σ := σ) ∘ w) (baseBeta A B) = jetULift β := by
    rw [jetEval_map,jetBase_mapBeta,jetBase_lift]
  have hc : jetEval φ (jetULift (σ := σ) ∘ w)
      (basePolynomial A * MvPolynomial.C (2:F)⁻¹) = jetULift c := by
    rw [jetEval_map,map_mul,jetBase_map,MvPolynomial.map_C,map_inv₀,map_ofNat,
      jetBase_lift,map_mul,basePolynomial_eval,MvPolynomial.aeval_C]
    rfl
  refine { w := w, x := rfl, inv := jetDisc_inv _ hd, α := α, β := β, c := c
           B := Polynomial.aeval (PowerSeries.X : PowerSeries K) (B.map φ)
           k := c*β*PowerSeries.C (6:K)⁻¹, l := β*PowerSeries.C (2:K)⁻¹
           hk := ?_, hl := ?_, polyα := baseAlpha A B, polyβ := baseBeta A B
           polyC := basePolynomial A * MvPolynomial.C (2:F)⁻¹
           polyK := 4 * ((basePolynomial A * MvPolynomial.C (2:F)⁻¹) * baseBeta A B *
             MvPolynomial.C (6:F)⁻¹)
           hα := ha, hβ := hb, hC := hc, hK := ?_, dw := jetDisc_derivative φ _ hd }
  · linear_combination c*β*six
  · linear_combination β*two
  · rw [map_mul,map_ofNat,map_mul,map_mul,hc,hb,jetEval_map,MvPolynomial.map_C,
      map_inv₀,map_ofNat,MvPolynomial.aeval_C]
    simp only [map_mul,jetULift_C,c]
    rfl

end Q484.CrystalFull
