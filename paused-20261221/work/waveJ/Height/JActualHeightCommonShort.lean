import JActualHeightCommonIntegral
import JActualHeightLiftMatrix
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

theorem actualCommonShortTransport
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
    ∀ Z : WeierstrassCurve (traceTransportBall K), [Z.IsElliptic] →
      Z.map (residue _) = Y.map (ResidueField.map α) →
      ∃ B : Matrix (Fin 2) (Fin 2) K, TransportLineIntrinsic Z H B ∧ B.det = 1 ∧
        (∀ C, TransportLineIntrinsic Z H C → C = B) ∧
        ∀ (φ : AddMonoid.End Y.toAffine.Point), TraceRationalMap φ → φ ≠ 0 →
          ∀ {M' : IntermediateField ℚ F} {Q' d' : (Matrix (Fin 2) (Fin 2) M')ˣ},
          TransportIntegralLine O L M' Y φ V v Q' d' →
          let w := (v.map j).map (algebraMap O F)
          let piShort := (!![(w.u:F),0;0,(↑w.u⁻¹:F)] * Q'.val.map M'.val *
            !![(↑w.u⁻¹:F),0;0,(w.u:F)]).map ι
          ∀ A, TransportIntegralAction O ι α Y φ Z A ↔ B⁻¹ * piShort * B = A := by
  intro j H Z _ hz
  obtain ⟨B,hB,det,uniq,common⟩ := actualCommonIntegralTransport hπ O ι α hvα Y ψ rat ne left Z hz
  refine ⟨B,hB,det,uniq,?_⟩
  intro φ hφ nφ M' Q' d' right w piShort A
  obtain ⟨existsAction, eq⟩ := common φ hφ nφ right
  have identify (D : Matrix (Fin 2) (Fin 2) K) (hD : TransportIntegralAction O ι α Y φ Z D) :
      B⁻¹ * piShort * B = D := by
    have e := eq D hD
    rw [actualShortLiftMatrix O L M' Y φ V v Q' d' right] at e
    exact e
  refine ⟨identify A, ?_⟩
  intro h
  obtain ⟨D,hD,_⟩ := existsAction
  rw [← h, identify D hD]
  exact hD
end Q484.Crystal
