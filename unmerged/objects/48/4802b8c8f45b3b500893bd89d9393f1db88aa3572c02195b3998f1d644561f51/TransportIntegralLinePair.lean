import Q484.CrystalFull.TransportIntegralLines
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

theorem transport_integral_line_pair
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
    {L M L' M' : IntermediateField ℚ F}
    {V : WeierstrassCurve (integralPart O.toSubring L)}
    {v : VariableChange (integralPart O.toSubring L)}
    {Q d : (Matrix (Fin 2) (Fin 2) M)ˣ}
    {V' : WeierstrassCurve (integralPart O.toSubring L')}
    {v' : VariableChange (integralPart O.toSubring L')}
    {Q' d' : (Matrix (Fin 2) (Fin 2) M')ˣ}
    (left : TransportIntegralLine O L M Y ψ V v Q d)
    (right : TransportIntegralLine O L' M' Y ψ V' v' Q' d') :
    let j := (integralPart O.toSubring L).subtype
    let j' := (integralPart O.toSubring L').subtype
    let H := (v.map j • V.map j).map α
    let H' := (v'.map j' • V'.map j').map α
    ∀ Z : WeierstrassCurve (traceTransportBall K), [Z.IsElliptic] →
      Z.map (residue _) = H.map (residue _) →
      ∃ C C' : Matrix (Fin 2) (Fin 2) K,
        TransportLineIntrinsic Z H C ∧ TransportLineIntrinsic Z H' C' ∧
        C.det = 1 ∧ C'.det = 1 ∧
        C⁻¹ * ((d * Q * d⁻¹).val.map M.val).map ι * C =
        C'⁻¹ * ((d' * Q' * d'⁻¹).val.map M'.val).map ι * C' := by
  intro j j' H H' Z _ hz
  obtain ⟨good,D,hd,a,U,r,f,e,hv,hf,rep,_,act,sur,spec,powers,dd,di⟩ := left
  obtain ⟨good',D',hd',a',U',r',f',e',hv',hf',rep',_,act',sur',spec',powers',dd',di'⟩ := right
  letI := good
  letI := good'
  letI := hd
  letI := hd'
  obtain ⟨C,C',hc,hc',det,det',eq⟩ := transport_lift_line_marked hπ O ι α hvα Y ψ rat ne
    (V.map j) (v.map j) D e hv f hf (V'.map j') (v'.map j') D' e' hv' f' hf'
    a _ rep _ act r sur spec powers a' _ rep' _ act' r' sur' spec' powers' Z hz
  refine ⟨C,C',hc,hc',det,det',?_⟩
  rw [Units.val_mul,Units.val_mul,Units.val_mul,Units.val_mul]
  simp only [Matrix.map_mul] at eq ⊢
  rw [dd,dd']
  change _ * (_ * _ * (d.inv.map M.val).map ι) * C = _ * (_ * _ * (d'.inv.map M'.val).map ι) * C'
  rw [di,di']
  exact eq
#print axioms transport_integral_line_pair
end Q484.Crystal

