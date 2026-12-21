import JActualHeightCanonicalPD
import JActualHeightGenericAction
import Q484.CrystalFull.LiftShortAction
import Q484.CrystalFull.TransportCohomSquare
namespace Q484.Crystal
open Q484.CrystalFull
variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]
    [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
set_option maxHeartbeats 5500000

theorem actualCanonicalLift (H : WeierstrassCurve.Affine R) [H.IsElliptic]
    (hv : ¬ IsUnit (p:R)) (c : TraceFrobRelated p 1 H H)
    {K : Type} [Field K] [CharZero K] [Algebra R K] [DecidableEq K] :
    let E := H.map (algebraMap R K)
    let e := (traceTransportBasis H).equiv
    let G := e.toLinearMap.comp ((actualRowLinear (c.matrix hv)).comp e.symm.toLinearMap)
    ∀ (a : AddMonoid.End E.toAffine.Point) (P : Matrix (Fin 2) (Fin 2) K),
      LiftShortAction E a P →
      (∀ [dec : DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
        (u : E.toAffine.FunctionField →ₐ[K] E.toAffine.FunctionField),
        tracePullEval A a u → ∃ T : Module.End K (transportH1 E),
          transportCohomRealizes E E u T ∧
          ∀ x, (traceCurveExtension H K).map (G x) =
            T ((traceCurveExtension H K).map x)) →
      P = traceGauge (-(E.b₂/12)) * (c.matrix hv).map (algebraMap R K) *
        traceGauge (E.b₂/12) := by
  intro E e G a P act generic
  obtain ⟨de,A,u,T,ev,real,eq⟩ := act
  obtain ⟨T',real',comm⟩ := @generic de A u ev
  have uniq : T = T' := transport_cohom_unique E E real real'
  have mat : transportCohomMatrix E E T' = (c.matrix hv).map (algebraMap R K) :=
    actualPDGenericAction H hv c G (actualCanonicalPD H hv c) T' comm
  rw [eq,uniq,mat]
end Q484.Crystal

