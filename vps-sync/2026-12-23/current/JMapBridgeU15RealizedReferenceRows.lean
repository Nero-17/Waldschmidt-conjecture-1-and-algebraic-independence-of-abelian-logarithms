import Q484Recovery055
import JMapBridgeU15ReferencePowerShort
import Q484.CrystalFull.TransportTwoRows

namespace Q484.Crystal
open Q484.CrystalFull KaehlerDifferential
set_option maxHeartbeats 5500000

/- Q484Recovery048, comparison at the chosen lift. Use the actual H,hv,a₁
and identify the general α with a before supplying its short action and
the two primitives on every atlas. Recovery055 supplies the rows below at
the very same A,u,ev. The geometric realization act and the reference
relations b,c,w must come from that lift and the chosen reference curve.
The identification for general α is still an external obligation. -/
theorem u15RealizedReferenceRows {R K : Type} [CommRing R] [Field K]
    [CharZero K] [DecidableEq K] [Algebra R K]
    {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    (H : WeierstrassCurve.Affine R) [H.IsElliptic] (hv : ¬ IsUnit (p:R))
    (a₁ : TraceFrobRelated p 1 H H) :
    let E := H.map (algebraMap R K)
    let F := (a₁.matrix hv).map (algebraMap R K)
    ∀ (a : AddMonoid.End E.toAffine.Point) (P : Matrix (Fin 2) (Fin 2) K),
      LiftShortAction E a P →
      (∀ [dec : DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
        (u : E.toAffine.FunctionField →ₐ[K] E.toAffine.FunctionField),
        tracePullEval A a u →
        (∃ x : E.toAffine.FunctionField,
          pdPull u (transportGenericForm E.toAffine (1,0)) -
            transportGenericForm E.toAffine (F 0 0,F 0 1) =
              D K E.toAffine.FunctionField x) ∧
        (∃ y : E.toAffine.FunctionField,
          pdPull u (transportGenericForm E.toAffine (0,1)) -
            transportGenericForm E.toAffine (F 1 0,F 1 1) =
              D K E.toAffine.FunctionField y)) →
      ∀ [dec : DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
        (u : E.toAffine.FunctionField →ₐ[K] E.toAffine.FunctionField),
        tracePullEval A a u → ∀ G : Module.End K (transportH1 E),
        transportCohomRealizes E E u G →
        (∀ i : Fin 2, transportGenericPull E.toAffine E.toAffine u
          (if i = 0 then (1,0) else (0,1)) (F i 0,F i 1)) ∧
        transportCohomMatrix E E G = F ∧
        ∀ (n : ℕ) (W : WeierstrassCurve.Affine R) [W.IsElliptic]
          (b : TraceFrobRelated p 0 H W) (c : TraceFrobRelated p 0 W H)
          (w : TraceFrobRelated p n W W),
          (transportCohomMatrix E E G) ^ n =
            (c.matrix hv * w.matrix hv * b.matrix hv).map (algebraMap R K) ∧
          P ^ n = traceGauge (-(E.b₂/12)) * (transportCohomMatrix E E G) ^ n *
            traceGauge (E.b₂/12) ∧
          P ^ n = traceGauge (-(E.b₂/12)) *
            (c.matrix hv * w.matrix hv * b.matrix hv).map (algebraMap R K) *
            traceGauge (E.b₂/12) := by
  intro E F a P action prim dec A u ev G act
  have rows := (u15Recovery055 (K := K) H hv a₁ a P action prim).2 (dec := dec) A u ev
  have same : transportCohomMatrix E E G = F :=
    (transport_generic_two_rows E u G act F rows).symm
  refine ⟨rows,same,?_⟩
  intro n W inst b c w
  have mapped : ((a₁.matrix hv) ^ n).map (algebraMap R K) = F ^ n :=
    map_pow (algebraMap R K).mapMatrix (a₁.matrix hv) n
  have power : (transportCohomMatrix E E G) ^ n =
      (c.matrix hv * w.matrix hv * b.matrix hv).map (algebraMap R K) := by
    rw [same,transport_frob_reference_powers hv a₁ b c n w,mapped]
  have gauge := u15ReferencePowerShort (K := K) H hv a₁ W b c a P action prim n w
  refine ⟨power,?_,gauge⟩
  rw [power]
  exact gauge

#print axioms u15RealizedReferenceRows
end Q484.Crystal
