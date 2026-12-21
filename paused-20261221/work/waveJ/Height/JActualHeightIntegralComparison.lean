import Q484.CrystalFull.TransportIntegralNaturality
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000


theorem actualIntegralComparison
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
      ∃ T : Matrix (Fin 2) (Fin 2) K, TransportLineIntrinsic Z Z' T ∧ T.det = 1 ∧
        (∀ S, TransportLineIntrinsic Z Z' S → S = T) ∧
        ∀ R R' : Matrix (Fin 2) (Fin 2) K, R' * T = T * R →
          (TransportIntegralAction O ι α Y ψ Z R ↔ TransportIntegralAction O ι α Y ψ Z' R') := by
  intro j H Z Z' _ _ hz hz'
  obtain ⟨A,B,ha,hb,ua,ub,T,ht,det,nat,unique⟩ :=
    transport_integral_naturality hπ O ι α hvα Y ψ rat ne left Z Z' hz hz'
  refine ⟨T,ht,det,unique,?_⟩
  intro R R' eq
  have unit : IsUnit T.det := by rw [det]; exact isUnit_one
  constructor
  · intro h
    rw [ua R h, ← nat] at eq
    have he := congrArg (fun X => X * T⁻¹) eq
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv T unit, Matrix.mul_one] at he
    rw [he]
    exact @hb
  · intro h
    rw [ub R' h, nat] at eq
    have he := congrArg (fun X => T⁻¹ * X) eq
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul T unit, Matrix.one_mul] at he
    rw [← he]
    exact @ha
end Q484.Crystal
