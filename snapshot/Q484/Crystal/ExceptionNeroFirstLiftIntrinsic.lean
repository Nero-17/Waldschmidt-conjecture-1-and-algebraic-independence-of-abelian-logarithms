import Q484.Crystal.ExceptionNeroFirstLiftSquare
import Q484.CrystalFull.TransportIntrinsicComp23
namespace Q484.Crystal.NeroFirstCopy
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000


theorem firstLiftIntrinsic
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
    (left : TransportIntegralLine O L M Y ψ V v Q d)
    (R H Z : WeierstrassCurve (traceTransportBall K)) [R.IsElliptic] [H.IsElliptic] [Z.IsElliptic]
    (hr : R.map (residue _) = Y.map (ResidueField.map α))
    (hh : H.map (residue _) = Y.map (ResidueField.map α))
    (hz : Z.map (residue _) = Y.map (ResidueField.map α))
    (Z' : WeierstrassCurve (traceTransportBall K)) [Z'.IsElliptic]
    (hz' : Z'.map (residue _) = Y.map (ResidueField.map α))
    (U U' S T C G P : Matrix (Fin 2) (Fin 2) K)
    (src : TransportLineIntrinsic R Z U) (dst : TransportLineIntrinsic R Z' U')
    (du : U.det = 1) (du' : U'.det = 1)
    (hs : TransportLineIntrinsic H Z S) (ht : TransportLineIntrinsic H Z' T)
    (hc : TransportLineIntrinsic R H C)
    (act : ((d * Q * d⁻¹).val.map M.val).map ι * C = C * G)
    (selected : P * S = T * ((d * Q * d⁻¹).val.map M.val).map ι) :
    U'⁻¹ * P = G * U⁻¹ := by
  have hp : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have small : ‖(p:K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K),norm_algebraMap,norm_one,mul_one]
    exact Padic.norm_p_lt_one
  have a := transport_intrinsic_comp23 hπ O ι α hvα Y ψ rat ne left R H Z hr hh hz hs hc
  have b := transport_intrinsic_comp23 hπ O ι α hvα Y ψ rat ne left R H Z' hr hh hz' ht hc
  refine firstLiftSquare _ _ _ _ _ _ _ _ act selected ?_ ?_
  · rw [a.unique src (hr.trans hz.symm) (p:K) hp small]
    exact Matrix.nonsing_inv_mul _ (by rw [du]; exact isUnit_one)
  · rw [b.unique dst (hr.trans hz'.symm) (p:K) hp small]
    exact Matrix.nonsing_inv_mul _ (by rw [du']; exact isUnit_one)

#print axioms firstLiftIntrinsic
end Q484.Crystal.NeroFirstCopy
