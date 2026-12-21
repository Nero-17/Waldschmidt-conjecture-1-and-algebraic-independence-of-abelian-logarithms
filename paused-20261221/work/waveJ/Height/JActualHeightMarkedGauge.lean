import JActualHeightLiftMatrix
import JActualHeightIntegralFrob
namespace Q484.Crystal
open Q484.CrystalFull IsLocalRing WeierstrassCurve
set_option maxHeartbeats 4500000
variable {F K : Type} [Field F] [CharZero F] [DecidableEq F] [NormedField K] [IsUltrametricDist K]
    (O : ValuationSubring F) [DecidableEq (ResidueField O)]

theorem actualMarkedGauge (ι : F →+* K) (α : O →+* traceTransportBall K)
    (hvα : (traceTransportBall K).subtype.comp α = ι.comp (algebraMap O F))
    (L M : IntermediateField ℚ F)
    (Y : WeierstrassCurve (ResidueField O)) [Y.IsElliptic] (ψ : AddMonoid.End Y.toAffine.Point)
    (V : WeierstrassCurve (integralPart O.toSubring L))
    (v : VariableChange (integralPart O.toSubring L))
    (Q d : (Matrix (Fin 2) (Fin 2) M)ˣ) (line : TransportIntegralLine O L M Y ψ V v Q d) :
    let j := (integralPart O.toSubring L).subtype
    let w := v.map j
    let f := (traceTransportBall K).subtype
    let u := f (α (w.u : O))
    let z := f (α (↑w.u⁻¹ : O))
    ((d * Q * d⁻¹).val.map M.val).map ι =
      !![u,0;0,z] * (Q.val.map M.val).map ι * !![z,0;0,u] := by
  intro j w f u z
  have eq := actualShortLiftMatrix O L M Y ψ V v Q d line
  have coord (x : O) : ι (algebraMap O F x) = f (α x) :=
    (DFunLike.congr_fun hvα x).symm
  have diag (a b : O) :
      (!![algebraMap O F a,0;0,algebraMap O F b] : Matrix (Fin 2) (Fin 2) F).map ι =
        !![f (α a),0;0,f (α b)] := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp <;> first | exact coord a | exact coord b
  rw [eq,Matrix.map_mul,Matrix.map_mul]
  change (!![algebraMap O F (w.u : O),0;0,algebraMap O F (↑w.u⁻¹ : O)] :
      Matrix (Fin 2) (Fin 2) F).map ι * (Q.val.map M.val).map ι *
      (!![algebraMap O F (↑w.u⁻¹ : O),0;0,algebraMap O F (w.u : O)] :
      Matrix (Fin 2) (Fin 2) F).map ι = _
  rw [diag,diag]
end Q484.Crystal


