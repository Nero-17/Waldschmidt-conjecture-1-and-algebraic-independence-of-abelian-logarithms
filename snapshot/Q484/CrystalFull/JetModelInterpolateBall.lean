import Q484.CrystalFull.JetModelInterpolate
import Q484.CrystalFull.JetModelFiber

namespace Q484.CrystalFull
open Q484.Crystal
variable {F K S : Type*} [Field F] [NormedField K] [IsUltrametricDist K] [CommRing S]

theorem jetModelInterpolate_unit (x : traceTransportBall K) (h : ‖(x : K)‖ = 1) :
    IsUnit x := by
  have hx : (x : K) ≠ 0 := norm_pos_iff.mp (h.symm ▸ zero_lt_one)
  apply isUnit_iff_exists_inv.mpr
  have hi : ‖(x : K)⁻¹‖ ≤ 1 := by rw [norm_inv,h,inv_one]
  exact ⟨⟨(x : K)⁻¹,hi⟩,Subtype.ext (mul_inv_cancel₀ hx)⟩

theorem jetModelInterpolate_elliptic (φ : F →+* K) (E₀ : WeierstrassCurve F)
    (c d : Fin 5 → traceTransportBall K)
    (eqC : φ ∘ jetModelCoeffs E₀ = (traceTransportBall K).subtype ∘ c)
    (hΔ : ‖φ E₀.Δ‖ = 1) :
    ((jetModelFive c d).map (Polynomial.evalRingHom 0)).IsElliptic := by
  have h : ((jetModelFive c d).map (Polynomial.evalRingHom 0)).map
      (traceTransportBall K).subtype = E₀.map φ := by
    rw [jetModelFive_center]
    ext1
    · exact (congrFun eqC 0).symm
    · exact (congrFun eqC 1).symm
    · exact (congrFun eqC 2).symm
    · exact (congrFun eqC 3).symm
    · exact (congrFun eqC 4).symm
  have eq := congrArg WeierstrassCurve.Δ h
  rw [WeierstrassCurve.map_Δ] at eq
  have hφ : (E₀.map φ).Δ = φ E₀.Δ := by rw [WeierstrassCurve.map_Δ]
  constructor
  exact jetModelInterpolate_unit _ ((congrArg norm (eq.trans hφ)).trans hΔ)

theorem jetModelInterpolate_injective (J J' : WeierstrassCurve (traceTransportBall K))
    (h : J.map (traceTransportBall K).subtype = J'.map (traceTransportBall K).subtype) :
    J = J' := by
  ext1
  · exact Subtype.ext (congrArg WeierstrassCurve.a₁ h)
  · exact Subtype.ext (congrArg WeierstrassCurve.a₂ h)
  · exact Subtype.ext (congrArg WeierstrassCurve.a₃ h)
  · exact Subtype.ext (congrArg WeierstrassCurve.a₄ h)
  · exact Subtype.ext (congrArg WeierstrassCurve.a₆ h)

private theorem jetModelInterpolate_eval (φ : F →+* K) (W : WeierstrassCurve (Polynomial F))
    (u : F) :
    W.map ((Polynomial.evalRingHom (φ u)).comp (Polynomial.mapRingHom φ)) =
      (W.map (Polynomial.evalRingHom u)).map φ := by
  ext1 <;> exact Polynomial.eval_map_apply φ u

theorem jetModelInterpolate_last (f : S →+* K) (L : WeierstrassCurve S)
    (c d : Fin 5 → traceTransportBall K)
    (close : ∀ k, ‖(c k : K) - f (jetModelCoeffs L k)‖ < 1)
    (u : K) (hu : ‖u‖ < 1) (k : Fin 5) :
    ‖((fun j => (c j : K) - f (jetModelCoeffs L j)) +
      u • (fun j => (d j : K))) k‖ < 1 := by
  change ‖(c k : K) - f (jetModelCoeffs L k) + u * (d k : K)‖ < 1
  apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
  rw [norm_mul]
  exact max_lt (close k) ((mul_le_of_le_one_right (norm_nonneg u)
    (show ‖(d k : K)‖ ≤ 1 from (d k).property)).trans_lt hu)

variable [CompleteSpace K]

theorem jetModelInterpolate_fibers (φ : F →+* K) (f : S →+* K) (hf : ∀ x, ‖f x‖ ≤ 1)
    (L : WeierstrassCurve S) (E₀ E : WeierstrassCurve F) (u : F) (hu : u ≠ 0)
    (c d : Fin 5 → traceTransportBall K)
    (eqC : φ ∘ jetModelCoeffs E₀ = (traceTransportBall K).subtype ∘ c)
    (eqD : φ ∘ jetModelSlope E₀ E u = (traceTransportBall K).subtype ∘ d)
    (close : ∀ k, ‖(c k : K) - f (jetModelCoeffs L k)‖ < 1)
    (last : ∀ k, ‖((fun j => (c j : K) - f (jetModelCoeffs L j)) +
      φ u • (fun j => (d j : K))) k‖ < 1)
    (J₀ J : WeierstrassCurve (traceTransportBall K))
    (h₀ : J₀.map (traceTransportBall K).subtype = E₀.map φ)
    (h : J.map (traceTransportBall K).subtype = E.map φ) :
    let a := fun k => (c k : K) - f (jetModelCoeffs L k)
    let v := fun k => (d k : K)
    (jetModelUniversal L).map (traceIntegralEval f hf a close) = J₀ ∧
    (jetModelUniversal L).map (traceIntegralEval f hf (a + φ u • v) last) = J := by
  intro a v
  have e₀ := jetModelFiber_center φ (traceTransportBall K).subtype f hf L c d
    _ _ eqC eqD close
  have e := jetModelFiber φ (traceTransportBall K).subtype f hf L c d
    _ _ eqC eqD (φ u) last
  have eval₀ := jetModelInterpolate_eval φ
    (jetModelFive (jetModelCoeffs E₀) (jetModelSlope E₀ E u)) 0
  rw [map_zero,jetModelInterpolate_center] at eval₀
  have eval := jetModelInterpolate_eval φ
    (jetModelFive (jetModelCoeffs E₀) (jetModelSlope E₀ E u)) u
  rw [jetModelInterpolate_endpoint E₀ E u hu] at eval
  exact ⟨jetModelInterpolate_injective _ _ (e₀.trans (eval₀.trans h₀.symm)),
    jetModelInterpolate_injective _ _ (e.trans (eval.trans h.symm))⟩

end Q484.CrystalFull
