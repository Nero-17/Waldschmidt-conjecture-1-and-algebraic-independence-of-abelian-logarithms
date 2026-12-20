import Q484.CrystalFull.TransportIntegralRead
import Q484.CrystalFull.TransportIntegralLineAction
import Q484.CrystalFull.TransportIntegralLineReduction
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000


theorem transport_integral_between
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
      ∃ A B : Matrix (Fin 2) (Fin 2) K,
        TransportIntegralAction O ι α Y ψ Z A ∧
        TransportIntegralAction O ι α Y ψ Z' B ∧
        (∀ U, TransportIntegralAction O ι α Y ψ Z U → U = A) ∧
        (∀ U, TransportIntegralAction O ι α Y ψ Z' U → U = B) ∧
        ∀ C D T : Matrix (Fin 2) (Fin 2) K,
          TransportLineIntrinsic Z H C → TransportLineIntrinsic Z' H D →
          D * T = C → T.det = 1 ∧ B * T = T * A := by
  intro j H Z Z' _ _ hz hz'
  have unique := transport_integral_line_unique hπ O ι α hvα Y ψ rat ne left
  obtain ⟨A,ha,ua⟩ := unique Z hz
  obtain ⟨B,hb,ub⟩ := unique Z' hz'
  refine ⟨A,B,ha,hb,ua,ub,?_⟩
  intro C D T hc hd prod
  have hn : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hs : ‖(p:K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K),norm_algebraMap,norm_one,mul_one]
    exact Padic.norm_p_lt_one
  obtain ⟨dc,ec⟩ := ha.read hz left (p:K) hn hs C hc
  obtain ⟨dd,ed⟩ := hb.read hz' left (p:K) hn hs D hd
  constructor
  · rw [← prod, Matrix.det_mul, dd, one_mul] at dc
    exact dc
  · have eq : D * (B * T) = D * (T * A) := by
      rw [← Matrix.mul_assoc, ← ed, Matrix.mul_assoc, prod, ec, ← prod, Matrix.mul_assoc]
    have e := congrArg (D⁻¹ * ·) eq
    rwa [← Matrix.mul_assoc D⁻¹ D, ← Matrix.mul_assoc D⁻¹ D, Matrix.nonsing_inv_mul D
      (by rw [dd]; exact isUnit_one), Matrix.one_mul, Matrix.one_mul] at e
#print axioms transport_integral_between
end Q484.Crystal

