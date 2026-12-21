import JActualHeightGenericRows
namespace Q484.Crystal
open Q484.CrystalFull KaehlerDifferential
set_option maxHeartbeats 5500000
theorem actualGenericPrimitives {R K : Type} [CommRing R] [Field K]
    [CharZero K] [DecidableEq K] [Algebra R K]
    {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    (H : WeierstrassCurve.Affine R) [H.IsElliptic] (hv : ¬ IsUnit (p:R))
    (c : TraceFrobRelated p 1 H H) :
    let E := H.map (algebraMap R K)
    let F := (c.matrix hv).map (algebraMap R K)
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
      P = traceGauge (-(E.b₂/12)) * F * traceGauge (E.b₂/12) := by
  intro E F a P h prim
  apply actualGenericCrystallineRows (K := K) H hv c a P h
  intro dec A u ev i
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := @prim dec A u ev
  unfold transportGenericPull
  fin_cases i
  · exact ⟨x,hx⟩
  · exact ⟨y,hy⟩
end Q484.Crystal
