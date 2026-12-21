import JActualHeightIntegralComparison
import JActualHeightFrobSquare
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000


theorem actualIntegralFrobComparison
    [Algebra ℤ_[p] (traceTransportBall K)] (hv : ¬ IsUnit (p:traceTransportBall K))
    (hπ : ‖(p:K)‖ = 1/(p:ℝ))
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    (O : ValuationSubring F)
    [CharP (ResidueField O) p] [Algebra (ZMod p) (ResidueField O)]
    [Algebra.IsAlgebraic (ZMod p) (ResidueField O)]
    (ι : F →+* K) (α : O →+* traceTransportBall K)
    (hvα : (traceTransportBall K).subtype.comp α = ι.comp (algebraMap O F))
    [IsLocalHom α] [DecidableEq (ResidueField O)] [Infinite (ResidueField O)]
    (Y : WeierstrassCurve (ResidueField O)) [Y.IsElliptic]
    (ψ : AddMonoid.End Y.toAffine.Point) (rat : TraceRationalMap ψ) (ne : ψ ≠ 0)
    {L M : IntermediateField ℚ F}
    {V : WeierstrassCurve (integralPart O.toSubring L)}
    {v : VariableChange (integralPart O.toSubring L)}
    {Q d : (Matrix (Fin 2) (Fin 2) M)ˣ}
    (left : TransportIntegralLine O L M Y ψ V v Q d) :
    
    let j := (integralPart O.toSubring L).subtype
    let H := (v.map j • V.map j).map α
    ∀ (Z Z' : WeierstrassCurve (traceTransportBall K)) [Z.IsElliptic] [Z'.IsElliptic],
      Z.map (residue _) = Y.map (ResidueField.map α) →
      Z'.map (residue _) = Y.map (ResidueField.map α) →
      ∀ {r : ℕ} (a : TraceFrobRelated p r Z.toAffine Z.toAffine)
        (b : TraceFrobRelated p 0 Z.toAffine Z'.toAffine)
        (w : TraceFrobRelated p r Z'.toAffine Z'.toAffine),
        let f := (traceTransportBall K).subtype
        let u := -((f Z.a₁)^2 + 4 * f Z.a₂) / 12
        let v := -((f Z'.a₁)^2 + 4 * f Z'.a₂) / 12
        let T := traceGauge v * (b.matrix hv).map f * traceGauge (-u)
        let U := traceGauge u * (a.matrix hv).map f * traceGauge (-u)
        let V' := traceGauge v * (w.matrix hv).map f * traceGauge (-v)
        TransportLineIntrinsic Z Z' T →
          (TransportIntegralAction O ι α Y ψ Z U ↔ TransportIntegralAction O ι α Y ψ Z' V') := by
  intro j H Z Z' _ _ hz hz' r a b w f u v T U V' ht
  obtain ⟨S,_,_,unique,compare⟩ :=
    actualIntegralComparison hπ O ι α hvα Y ψ rat ne left Z Z' hz hz'
  apply compare U V'
  rw [← unique T ht]
  exact actualFrobGaugeSquare hv f a b w u v
end Q484.Crystal
