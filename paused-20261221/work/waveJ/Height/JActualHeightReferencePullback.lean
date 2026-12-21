import JActualHeightFrobReference
import JActualHeightCommonShort
import JActualHeightIdentity
import JActualHeightIntrinsic
open MvPowerSeries
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000


theorem actualReferencePullback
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
    {R₀ : Type} [CommRing R₀] [IsDomain R₀] [CharZero R₀] [Algebra ℤ_[p] R₀]
    [IsAdicComplete (Ideal.span {(p:R₀)}) R₀]
    [IsAdicComplete (Ideal.span {(p:MvPowerSeries (Fin 5) R₀)}) (MvPowerSeries (Fin 5) R₀)]
    {k : ℕ} (hq : 1 < p^k) (hpow : ∀ x : R₀, x^(p^k)-x ∈ Ideal.span {(p:R₀)})
    (hx : ¬ IsUnit (p:R₀)) (hu : ¬ IsUnit (p:MvPowerSeries (Fin 5) R₀))
    (g : R₀ →+* K) (hg : ∀ x, ‖g x‖ ≤ 1) (inj : Function.Injective g)
    (refCurve : WeierstrassCurve R₀) [refCurve.IsElliptic]
    (refRed : Y.map (ResidueField.map α) = refCurve.map
      ((residue (traceTransportBall K)).comp (g.codRestrict (traceTransportBall K) hg)))
    (ψ : AddMonoid.End Y.toAffine.Point) (rat : TraceRationalMap ψ) (ne : ψ ≠ 0)
    {L M : IntermediateField ℚ F}
    {V : WeierstrassCurve (integralPart O.toSubring L)}
    {v : VariableChange (integralPart O.toSubring L)}
    {Q d : (Matrix (Fin 2) (Fin 2) M)ˣ}
    (left : TransportIntegralLine O L M Y ψ V v Q d) :
    
    let j := (integralPart O.toSubring L).subtype
    let H := (v.map j • V.map j).map α
    letI : H.IsElliptic := (left.reduction α).2.1
    let coordChange := (v.map j).map (algebraMap O F)
    let piShort := (!![(coordChange.u:F),0;0,(↑coordChange.u⁻¹:F)] * Q.val.map M.val *
      !![(↑coordChange.u⁻¹:F),0;0,(coordChange.u:F)]).map ι
    TransportIntegralAction O ι α Y ψ H piShort ∧
    ∀ (Z : WeierstrassCurve (traceTransportBall K)) [Z.IsElliptic],
      Z.map (residue _) = Y.map (ResidueField.map α) →
      ∀ {r : ℕ} (a : TraceFrobRelated p r H.toAffine H.toAffine)
        (b : TraceFrobRelated p 0 H.toAffine Z.toAffine)
        (w : TraceFrobRelated p r Z.toAffine Z.toAffine),
        let f := (traceTransportBall K).subtype
        let u := -((f H.a₁)^2 + 4 * f H.a₂) / 12
        let t := -((f Z.a₁)^2 + 4 * f Z.a₂) / 12
        let U := traceGauge u * (a.matrix hv).map f * traceGauge (-u)
        let W := traceGauge t * (w.matrix hv).map f * traceGauge (-t)
        (piShort = U ↔ TransportIntegralAction O ι α Y ψ Z W) := by
  intro j H ch piShort
  letI : H.IsElliptic := (left.reduction α).2.1
  have red : H.map (residue _) = Y.map (ResidueField.map α) := (left.reduction α).1
  obtain ⟨B,hB,_,_,act⟩ := actualCommonShortTransport hπ O ι α hvα Y ψ rat ne left H red
  have ident : B = 1 := actualIntrinsicIdentity hB
  have base (D : Matrix (Fin 2) (Fin 2) K) :
      TransportIntegralAction O ι α Y ψ H D ↔ piShort = D := by
    have e := act ψ rat ne left D
    have oneInv : (1 : Matrix (Fin 2) (Fin 2) K)⁻¹ = 1 :=
      Matrix.inv_eq_right_inv (one_mul 1)
    rw [ident, oneInv, one_mul, mul_one] at e
    exact e
  refine ⟨(base piShort).mpr rfl, ?_⟩
  intro Z _ hz r a b w f u t U W
  exact (base U).symm.trans (actualFrobReference hv hπ O ι α hvα Y hq hpow hx hu g hg inj
    refCurve refRed ψ rat ne left H Z red hz a b w)
end Q484.Crystal
