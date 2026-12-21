import IntegralLineConjugacy
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

theorem actual_transport_commuting_action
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
      Z.map (residue _) = H.map (residue _) →
      ∃ A : Matrix (Fin 2) (Fin 2) K, ∀ {L' M' : IntermediateField ℚ F}
        {V' : WeierstrassCurve (integralPart O.toSubring L')}
        {v' : VariableChange (integralPart O.toSubring L')}
        {Q' d' : (Matrix (Fin 2) (Fin 2) M')ˣ},
        TransportIntegralLine O L' M' Y ψ V' v' Q' d' →
        let j' := (integralPart O.toSubring L').subtype
        let H' := (v'.map j' • V'.map j').map α
        ∃ C : Matrix (Fin 2) (Fin 2) K, TransportLineIntrinsic Z H' C ∧
          C.det = 1 ∧ C⁻¹ * ((d' * Q' * d'⁻¹).val.map M'.val).map ι * C = A ∧
          ∀ T : Matrix (Fin 2) (Fin 2) K, A * T = T * A →
            let R := ((d' * Q' * d'⁻¹).val.map M'.val).map ι
            R * (C * T * C⁻¹) = (C * T * C⁻¹) * R := by
  intro j H Z _ hz
  obtain ⟨A, hA⟩ := transport_integral_line_conjugacy hπ O ι α hvα Y ψ rat ne left Z hz
  refine ⟨A, ?_⟩
  intro L' M' V' v' Q' d' right j' H'
  obtain ⟨C, hc, det, eq⟩ := hA right
  refine ⟨C, hc, det, eq, ?_⟩
  intro T hT R
  have hu : IsUnit C.det := by rw [det]; exact isUnit_one
  have hR : R = C * A * C⁻¹ := by
    change C⁻¹ * R * C = A at eq
    rw [← eq, ← Matrix.mul_assoc C (C⁻¹ * R) C, ← Matrix.mul_assoc C C⁻¹ R,
      Matrix.mul_nonsing_inv C hu, Matrix.one_mul, Matrix.mul_assoc R C C⁻¹,
      Matrix.mul_nonsing_inv C hu, Matrix.mul_one]
  have cancel (X : Matrix (Fin 2) (Fin 2) K) : C⁻¹ * (C * X) = X := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul C hu, Matrix.one_mul]
  rw [hR]
  simp only [Matrix.mul_assoc, cancel]
  simpa only [Matrix.mul_assoc] using congrArg (fun X => C * X * C⁻¹) hT
end Q484.Crystal
