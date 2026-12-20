import Q484.CrystalFull.LiftShortActionsGL
import Q484.CrystalFull.TransportFiniteDisk
namespace Q484.Crystal
open Q484.CrystalFull
variable {F K : Type*} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    [NormedField K] [CharZero K] [IsUltrametricDist K]
set_option maxHeartbeats 2000000

theorem lift_short_generic_map (E : WeierstrassCurve F) [E.IsElliptic]
    (a : AddMonoid.End E.toAffine.Point)
    {P : Matrix (Fin 2) (Fin 2) F} (act : LiftShortAction E a P)
    (ι : F →+* K) (V : WeierstrassCurve.Affine (traceTransportBall K))
    (eq : ι E.b₂ = (V.a₁:K)^2 + 4*(V.a₂:K)) :
    ∃ (_ : DecidableEq E.toAffine.FunctionField) (A : TraceAtlas E.toAffine) (u : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField) (G : Module.End F (transportH1 E)),
      tracePullEval A a u ∧ transportCohomRealizes E E u G ∧
      P.map ι = traceGauge (transportShortEntry V) * (transportCohomMatrix E E G).map ι *
        traceGauge (-transportShortEntry V) := by
  obtain ⟨inst,A,u,G,hg,hr,rfl⟩ := act
  refine ⟨inst,A,u,G,hg,hr,?_⟩
  have gauge (x : F) : (traceGauge x).map ι = traceGauge (ι x) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [traceGauge]
  rw [Matrix.map_mul,Matrix.map_mul,gauge,gauge,map_neg,map_div₀,map_ofNat,eq]
  simp only [transportShortEntry,neg_div,neg_neg]
#print axioms lift_short_generic_map
end Q484.Crystal

