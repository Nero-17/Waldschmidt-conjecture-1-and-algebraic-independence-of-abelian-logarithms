import Q484.Crystal.TraceTransportIntegralOrbit
namespace Q484.Crystal
open MvPowerSeries
variable {σ R K : Type*} [CommRing R] [NormedField K] [IsUltrametricDist K]
    (f : R →+* K) (hf : ∀ x, ‖f x‖ ≤ 1)
noncomputable def transportOriginMap : R →+* traceTransportBall K :=
  f.codRestrict (traceTransportBall K) hf

theorem transport_origin_coeff (β : R →+* traceTransportBall K)
    (hβ : ∀ x, (β x : K) = f x) :
    β.comp (constantCoeff : MvPowerSeries σ R →+* R) = traceIntegralConstant f hf := by
  exact RingHom.ext fun x => Subtype.ext (hβ (constantCoeff x))

theorem transport_origin_curve (A : WeierstrassCurve.Affine (MvPowerSeries σ R))
    (β : R →+* traceTransportBall K) (hβ : ∀ x, (β x : K) = f x) :
    (A.map (constantCoeff : MvPowerSeries σ R →+* R)).map β =
      A.map (traceIntegralConstant f hf) := by
  unfold WeierstrassCurve.Affine.map
  rw [WeierstrassCurve.map_map,transport_origin_coeff f hf β hβ]

theorem transport_origin_reference (A : WeierstrassCurve.Affine (MvPowerSeries σ R))
    [A.IsElliptic] :
    let Y₀ := A.map (constantCoeff : MvPowerSeries σ R →+* R)
    Y₀.IsElliptic ∧ Y₀.map (transportOriginMap f hf) = A.map (traceIntegralConstant f hf) ∧
    ∀ {T : Type*} [CommRing T] (π : traceTransportBall K →+* T),
      Y₀.map (π.comp (transportOriginMap f hf)) =
        (A.map (traceIntegralConstant f hf)).map π := by
  intro Y₀
  have h := transport_origin_curve f hf A (transportOriginMap f hf) (fun _ => rfl)
  refine ⟨inferInstance,h,?_⟩
  intro T _ π
  rw [← h]
  unfold WeierstrassCurve.Affine.map
  simp only [Y₀,WeierstrassCurve.Affine.map,WeierstrassCurve.map_map,RingHom.comp_assoc]
#print axioms transport_origin_reference
end Q484.Crystal
