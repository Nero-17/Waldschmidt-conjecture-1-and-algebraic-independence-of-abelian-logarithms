import JActualHeightReferencePullback
import JActualHeightIntegerFrob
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


theorem actualGoodModelPullback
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
    (left : TransportIntegralLine O L M Y ψ V v Q d)
    {R : Type} [CommRing R] [Algebra ℤ_[p] R]
      [IsAdicComplete (Ideal.span {(p:R)}) R] (hr : ¬ IsUnit (p:R))
      (f : R →+* traceTransportBall K) (q : R →+* ℚ_[p])
      (square : (traceTransportBall K).subtype.comp f = (algebraMap ℚ_[p] K).comp q)
      (E : WeierstrassCurve.Affine ℤ) (base : ℤ →+* R) [goodE : (E.map base).IsElliptic] :
    
    let j := (integralPart O.toSubring L).subtype
    let H := (v.map j • V.map j).map α
    letI : H.IsElliptic := (left.reduction α).2.1
    let coordChange := (v.map j).map (algebraMap O F)
    let piShort := (!![(coordChange.u:F),0;0,(↑coordChange.u⁻¹:F)] * Q.val.map M.val *
      !![(↑coordChange.u⁻¹:F),0;0,(coordChange.u:F)]).map ι
    let A := E.map base
    let Z := A.map f
    let a := actualIntegerRelated (p := p) E base
    let t := -((q A.a₁)^2 + 4 * q A.a₂) / 12
    let F₀ := traceGauge t * (a.matrix hr).map q * traceGauge (-t)
    Z.map (residue _) = Y.map (ResidueField.map α) →
      ∀ (c : TraceFrobRelated p 1 H.toAffine H.toAffine)
        (b : TraceFrobRelated p 0 H.toAffine Z),
        let j₀ := (traceTransportBall K).subtype
        let u := -((j₀ H.a₁)^2 + 4 * j₀ H.a₂) / 12
        (piShort = traceGauge u * (c.matrix hv).map j₀ * traceGauge (-u) ↔
          TransportIntegralAction O ι α Y ψ Z (F₀.map (algebraMap ℚ_[p] K))) := by
  intro j H ch piShort A Z a t F₀ hz c b j₀ u
  letI : H.IsElliptic := (left.reduction α).2.1
  have comparison := (actualReferencePullback hv hπ O ι α hvα Y hq hpow hx hu g hg inj
    refCurve refRed ψ rat ne left).2 Z hz c b (a.map f)
  have scalar := actualGoodModelScalarFrob hr hv f q (algebraMap ℚ_[p] K) j₀ square E base
  refine comparison.trans ?_
  exact iff_of_eq (congrArg (fun D => TransportIntegralAction O ι α Y ψ Z D) scalar)
end Q484.Crystal
