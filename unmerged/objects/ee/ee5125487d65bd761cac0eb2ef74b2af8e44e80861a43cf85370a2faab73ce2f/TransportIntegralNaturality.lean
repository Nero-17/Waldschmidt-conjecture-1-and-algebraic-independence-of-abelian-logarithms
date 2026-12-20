import Q484.CrystalFull.TransportIntegralBetween
import Q484.CrystalFull.TransportLineTriangle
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


theorem transport_integral_naturality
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

        ∃ T : Matrix (Fin 2) (Fin 2) K, TransportLineIntrinsic Z Z' T ∧
          T.det = 1 ∧ B * T = T * A ∧
          ∀ U, TransportLineIntrinsic Z Z' U → U = T := by
  intro j H Z Z' _ _ hz hz'
  obtain ⟨A,B,ha,hb,ua,ub,eq⟩ := transport_integral_between hπ O ι α hvα Y ψ rat ne left Z Z' hz hz'
  refine ⟨A,B,ha,hb,ua,ub,?_⟩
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
  obtain ⟨C,D',T,hc,hd',ht,prod⟩ := transport_line_triangle O ι α G G c P P' target
    Z (hz.trans same) Z' (hz'.trans same)
  obtain ⟨det,nat⟩ := eq C D' T hc hd' prod
  refine ⟨T,ht,det,nat,fun W hw => hw.unique ht (hz.trans hz'.symm) (p:K)
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) ?_⟩
  rw [← map_natCast (algebraMap ℚ_[p] K),norm_algebraMap,norm_one,mul_one]
  exact Padic.norm_p_lt_one
#print axioms transport_integral_naturality
end Q484.Crystal
