import Q484.CrystalFull.JetModelFive
import Q484.Crystal.TraceTransportRamified

namespace Q484.CrystalFull
open Q484.Crystal
variable {F K : Type*} [Field F] [NormedField K] [IsUltrametricDist K]

noncomputable def jetModelSlope (E₀ E : WeierstrassCurve F) (u : F) (k : Fin 5) :=
  (jetModelCoeffs E k - jetModelCoeffs E₀ k) / u

theorem jetModelInterpolate_center (E₀ E : WeierstrassCurve F) (u : F) :
    (jetModelFive (jetModelCoeffs E₀) (jetModelSlope E₀ E u)).map
      (Polynomial.evalRingHom 0) = E₀ := by
  rw [jetModelFive_center]
  rfl

theorem jetModelInterpolate_endpoint (E₀ E : WeierstrassCurve F) (u : F) (hu : u ≠ 0) :
    (jetModelFive (jetModelCoeffs E₀) (jetModelSlope E₀ E u)).map
      (Polynomial.evalRingHom u) = E := by
  have he (k : Fin 5) : jetModelCoeffs E₀ k + u * jetModelSlope E₀ E u k =
      jetModelCoeffs E k := by
    unfold jetModelSlope
    rw [mul_div_cancel₀ _ hu]
    ring
  ext1 <;> simp [WeierstrassCurve.map,jetModelFive] <;> rw [mul_comm _ u]
  · exact he 0
  · exact he 1
  · exact he 2
  · exact he 3
  · exact he 4

omit [IsUltrametricDist K] in
theorem jetModelSlope_integral (φ : F →+* K) (E₀ E : WeierstrassCurve F)
    (u : F) (hu : u ≠ 0)
    (hd : ∀ k, ‖φ (jetModelCoeffs E k) - φ (jetModelCoeffs E₀ k)‖ ≤ ‖φ u‖)
    (k : Fin 5) : ‖φ (jetModelSlope E₀ E u k)‖ ≤ 1 := by
  rw [jetModelSlope,map_div₀,map_sub,norm_div]
  exact (div_le_one (norm_pos_iff.mpr ((map_ne_zero φ).mpr hu))).mpr (hd k)

theorem jetModelInterpolate (φ : F →+* K) (E₀ E : WeierstrassCurve F)
    (u : F) (hu : u ≠ 0) (h₀ : ∀ k, ‖φ (jetModelCoeffs E₀ k)‖ ≤ 1)
    (hd : ∀ k, ‖φ (jetModelCoeffs E k) - φ (jetModelCoeffs E₀ k)‖ ≤ ‖φ u‖) :
    ∃ c d : Fin 5 → traceTransportBall K,
      φ ∘ jetModelCoeffs E₀ = (traceTransportBall K).subtype ∘ c ∧
      φ ∘ jetModelSlope E₀ E u = (traceTransportBall K).subtype ∘ d ∧
      (jetModelFive (jetModelCoeffs E₀) (jetModelSlope E₀ E u)).map
        (Polynomial.evalRingHom 0) = E₀ ∧
      (jetModelFive (jetModelCoeffs E₀) (jetModelSlope E₀ E u)).map
        (Polynomial.evalRingHom u) = E := by
  exact ⟨fun k => ⟨_,h₀ k⟩, fun k => ⟨_,jetModelSlope_integral φ E₀ E u hu hd k⟩,
    rfl,rfl,jetModelInterpolate_center E₀ E u,jetModelInterpolate_endpoint E₀ E u hu⟩

omit [IsUltrametricDist K] in
theorem jetModelInterpolate_parameter (φ : F →+* K) (E₀ E : WeierstrassCurve F)
    (close : ∀ k, ‖φ (jetModelCoeffs E k) - φ (jetModelCoeffs E₀ k)‖ < 1)
    (w : F) (hw : w ≠ 0) (hsmall : ‖φ w‖ < 1) :
    ∃ u : F, u ≠ 0 ∧ ‖φ u‖ < 1 ∧
      ∀ k, ‖φ (jetModelCoeffs E k) - φ (jetModelCoeffs E₀ k)‖ ≤ ‖φ u‖ := by
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ
    (fun j => ‖φ (jetModelCoeffs E j) - φ (jetModelCoeffs E₀ j)‖) Finset.univ_nonempty
  by_cases h : jetModelCoeffs E k - jetModelCoeffs E₀ k = 0
  · refine ⟨w,hw,hsmall,fun j => ?_⟩
    have b := hk j (Finset.mem_univ j)
    rw [← map_sub φ (jetModelCoeffs E k),h,map_zero,norm_zero] at b
    exact b.trans (norm_nonneg _)
  · refine ⟨_,h,?_,fun j => ?_⟩
    · rw [map_sub]
      exact close k
    · rw [map_sub φ (jetModelCoeffs E k)]
      exact hk j (Finset.mem_univ j)

end Q484.CrystalFull
