import JActualHeightCommonShort
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

theorem actualShortCommute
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
          ∀ A, TransportIntegralAction O ι α Y φ Z A →
            ∀ F₀ : Matrix (Fin 2) (Fin 2) K,
              Commute A F₀ ↔ Commute piShort (B * F₀ * B⁻¹) := by
  intro j H Z _ hz
  obtain ⟨B,hB,det,uniq,common⟩ := actualCommonShortTransport hπ O ι α hvα Y ψ rat ne left Z hz
  refine ⟨B,hB,det,uniq,?_⟩
  intro φ hφ nφ M' Q' d' right w piShort A hA F₀
  have identify : B⁻¹ * piShort * B = A := (common φ hφ nφ right A).mp hA
  have hu : IsUnit B.det := by rw [det]; exact isUnit_one
  have cancel (X : Matrix (Fin 2) (Fin 2) K) : B * (B⁻¹ * X) = X := by
    rw [← mul_assoc, Matrix.mul_nonsing_inv B hu, one_mul]
  have cancel' (X : Matrix (Fin 2) (Fin 2) K) : B⁻¹ * (B * X) = X := by
    rw [← mul_assoc, Matrix.nonsing_inv_mul B hu, one_mul]
  rw [← identify]
  change (B⁻¹ * piShort * B) * F₀ = F₀ * (B⁻¹ * piShort * B) ↔
    piShort * (B * F₀ * B⁻¹) = (B * F₀ * B⁻¹) * piShort
  constructor
  · intro h
    simpa only [mul_assoc, cancel, Matrix.mul_nonsing_inv B hu, mul_one] using
      congrArg (fun X => B * X * B⁻¹) h
  · intro h
    simpa only [mul_assoc, cancel', Matrix.nonsing_inv_mul B hu, mul_one] using
      congrArg (fun X => B⁻¹ * X * B) h
end Q484.Crystal
