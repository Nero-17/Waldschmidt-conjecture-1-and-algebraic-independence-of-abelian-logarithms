import Q484Recovery049
import JActualHeightMarkedGaugeInverse
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

theorem recovery051_short_basis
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
        Z.map (residue _) = H'.map (residue _) →
        ∀ B : Matrix (Fin 2) (Fin 2) K, TransportLineIntrinsic Z H' B →
          let w := v'.map j'
          let f := (traceTransportBall K).subtype
          let u := f (α (w.u : O))
          let z := f (α (↑w.u⁻¹ : O))
          let D : Matrix (Fin 2) (Fin 2) K := !![u,0;0,z]
          let C : Matrix (Fin 2) (Fin 2) K := !![z,0;0,u]
          B.det = 1 ∧ D * C = 1 ∧ C * D = 1 ∧
            B⁻¹ * ((d' * Q' * d'⁻¹).val.map M'.val).map ι * B = A ∧
            (Q'.val.map M'.val).map ι = C * (B * A * B⁻¹) * D := by
  intro j H Z inst hz
  obtain ⟨A,hA⟩ := recovery049_integral_basis hπ O ι α hvα Y ψ rat ne left Z hz
  refine ⟨A, ?_⟩
  intro L' M' V' v' Q' d' right j' H' hz' B hB w f u z D C
  obtain ⟨det,eq⟩ := hA right hz' B hB
  obtain ⟨dc,cd,elim⟩ := actualMarkedGaugeInverse O ι α hvα L' M' Y ψ V' v' Q' d' right
  refine ⟨det,dc,cd,eq,(elim (B * A * B⁻¹)).mp ?_⟩
  have unit : IsUnit B.det := by rw [det]; exact isUnit_one
  rw [← eq, ← Matrix.mul_assoc B _ B, ← Matrix.mul_assoc B B⁻¹,
    Matrix.mul_nonsing_inv B unit, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv B unit, Matrix.mul_one]

#print axioms recovery051_short_basis
end Q484.Crystal
