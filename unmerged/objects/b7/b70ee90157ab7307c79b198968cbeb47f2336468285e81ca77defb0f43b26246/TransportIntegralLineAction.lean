import Q484.CrystalFull.TransportIntegralLinePair
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

theorem transport_integral_line_action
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
          C.det = 1 ∧ ((d' * Q' * d'⁻¹).val.map M'.val).map ι * C = C * A := by
  intro j H Z _ hz
  obtain ⟨B,_,hb,_,_,_,_⟩ := transport_integral_line_pair hπ O ι α hvα Y ψ rat ne left left Z hz
  refine ⟨B⁻¹ * ((d * Q * d⁻¹).val.map M.val).map ι * B,?_⟩
  intro L' M' V' v' Q' d' right j' H'
  obtain ⟨U,C,hu,hc,_,det,eq⟩ := transport_integral_line_pair hπ O ι α hvα Y ψ rat ne left right Z hz
  have hne : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp : ‖(p:K)‖ < 1 := by
    rw [hπ]
    have h : (1:ℝ) < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    simpa using one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 1) h
  refine ⟨C,hc,det,?_⟩
  rw [hb.unique hu hz (p:K) hne hp,eq,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv C (by rw [det]; exact isUnit_one),Matrix.one_mul]
#print axioms transport_integral_line_action
end Q484.Crystal
