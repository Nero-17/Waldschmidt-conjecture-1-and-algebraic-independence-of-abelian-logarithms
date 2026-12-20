import Q484.CrystalFull.TransportIntegralNaturality
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000


theorem transport_intrinsic_comp23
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
    {S C : Matrix (Fin 2) (Fin 2) K}
    (hs : TransportLineIntrinsic H Z S) (hc : TransportLineIntrinsic R H C) :
    TransportLineIntrinsic R Z (S*C) := by
  let j := (integralPart O.toSubring L).subtype
  obtain ⟨_,_,az,_,_,_,_⟩ := transport_integral_between hπ O ι α hvα Y ψ rat ne left Z R hz hr
  obtain ⟨J,hj,det,_⟩ := az left
  have hp : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have small : ‖(p:K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K),norm_algebraMap,norm_one,mul_one]
    exact Padic.norm_p_lt_one
  have same := (left.reduction α).1.symm
  obtain ⟨good,D,hd,a,U,r,f,e,hv,hf,rep,_,act,sur,spec,powers,dd,di⟩ := left
  letI := good
  letI := hd
  obtain ⟨P,P',_,_,c,h⟩ := transport_lift_comparison_marked hπ O ι α hvα Y ψ rat ne
    (V.map j) (v.map j) D e hv f hf (V.map j) (v.map j) D e hv f hf
    a _ rep _ act r sur spec powers a _ rep _ act r sur spec powers
  let G := v.map j • V.map j
  have comp := transport_shift_comparison (p:=p) O ι α G G c
    (transportVertical (residue O c) • Y) P P'
    ((transportVertical c • G).map (algebraMap O F))
    ((transportVertical c • G).map (algebraMap O F)) {c} ∅ (h ∅)
  have target := transport_shift_target O ι α G G c P P' comp
  obtain ⟨A,B,T,ha,hb,ht,prod⟩ := transport_line_triangle O ι α G G c P P' target
    R (hr.trans same) H (hh.trans same)
  obtain ⟨B',D',T',hb',hd',ht',prod'⟩ := transport_line_triangle O ι α G G c P P' target
    H (hh.trans same) Z (hz.trans same)
  obtain ⟨A',J',U',ha',hj',hu',prod''⟩ := transport_line_triangle O ι α G G c P P' target
    R (hr.trans same) Z (hz.trans same)
  rw [ht.unique hc (hr.trans hh.symm) _ hp small] at prod
  rw [ht'.unique hs (hh.trans hz.symm) _ hp small,
    hb'.unique hb (hh.trans same) _ hp small, hd'.unique hj (hz.trans same) _ hp small] at prod'
  rw [ha'.unique ha (hr.trans same) _ hp small, hj'.unique hj (hz.trans same) _ hp small] at prod''
  have eq : J * (S * C) = J * U' := by rw [← mul_assoc,prod',prod,prod'']
  have inv := Matrix.nonsing_inv_mul J (show IsUnit J.det by rw [det]; exact isUnit_one)
  have e := congrArg (fun t => J⁻¹ * t) eq
  simp only [← mul_assoc,inv,one_mul] at e
  rw [e]
  exact hu'
#print axioms transport_intrinsic_comp23
end Q484.Crystal
