import Q484.JointCrystal.Entry75LineUnique
import Q484.JointCrystal.Entry75LineWindow
namespace Q484.JointCrystal
open Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

theorem entry75IntegralWindow
    (hπ : ‖(p:K)‖ = 1/(p:ℝ))
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    (O : ValuationSubring F)
    [CharP (ResidueField O) p] [Algebra (ZMod p) (ResidueField O)]
    [Algebra.IsAlgebraic (ZMod p) (ResidueField O)]
    [Algebra.IsAlgebraic ℚ F] [Algebra F K] [IsScalarTower ℚ F K] [IsAlgClosed K]
    (α : O →+* traceTransportBall K)
    (hvα : (traceTransportBall K).subtype.comp α = (algebraMap F K).comp (algebraMap O F))
    [IsLocalHom α] [DecidableEq (ResidueField O)] [Infinite (ResidueField O)]
    (Y : WeierstrassCurve (ResidueField O)) [Y.IsElliptic]
    (ψ : AddMonoid.End Y.toAffine.Point) (rat : TraceRationalMap ψ) (ne : ψ ≠ 0)
    {L M : IntermediateField ℚ F}
    {V : WeierstrassCurve (integralPart O.toSubring L)}
    {v : VariableChange (integralPart O.toSubring L)}
    {Q d : (Matrix (Fin 2) (Fin 2) M)ˣ}
    (left : TransportIntegralLine O L M Y ψ V v Q d)
    (E : WeierstrassCurve F) [E.IsElliptic] (a : AddMonoid.End E.toAffine.Point)
    (cohom : Module.End F (transportH1 E)) (n b : ℕ)
    (dd : let w := (v.map (integralPart O.toSubring L).subtype).map (algebraMap O F)
          d.val.map M.val = !![(w.u:F),0;0,(↑w.u⁻¹:F)])
    (di : let w := (v.map (integralPart O.toSubring L).subtype).map (algebraMap O F)
          d.inv.map M.val = !![(↑w.u⁻¹:F),0;0,(w.u:F)])
    (win : let j := (integralPart O.toSubring L).subtype
           entry75LineWindow (p:=p) O α (V.map j) (v.map j) E a cohom n b (Q.val.map M.val))
    (Z : WeierstrassCurve (traceTransportBall K)) [Z.IsElliptic]
    (hz : Z.map (residue _) = Y.map (ResidueField.map α)) :
    (∃! A, TransportIntegralAction O (algebraMap F K) α Y ψ Z A) ∧
    ∀ A, TransportIntegralAction O (algebraMap F K) α Y ψ Z A →
      let j := (integralPart O.toSubring L).subtype
      let w := (v.map j).map (algebraMap O F)
      let H := (v.map j • V.map j).map α
      ∃ G, TransportLineIntrinsic Z H G ∧
        (∀ G', TransportLineIntrinsic Z H G' → G' = G) ∧ G.det = 1 ∧
        let Bp := (!![(↑w.u⁻¹:F),0;0,(w.u:F)] : Matrix (Fin 2) (Fin 2) F).map (algebraMap F K) * G
        Bp.det = 1 ∧ A = Bp⁻¹ * (Q.val.map M.val).map (algebraMap F K) * Bp ∧
          entry75WaveWindow E a cohom n b (Q.val.map M.val) p Bp := by
  let j := (integralPart O.toSubring L).subtype
  let w := (v.map j).map (algebraMap O F)
  have same := hz.trans (left.reduction α).1.symm
  obtain ⟨G,hG,uniqueG,detG,detBp,conj,wave⟩ := win Z same
  obtain ⟨uniq,identify⟩ := entry75LineUniqueDiag hπ O (algebraMap F K) α hvα Y ψ rat ne
    left Z hz G hG w dd di
  exact ⟨uniq,fun A hA => ⟨G,hG,uniqueG,detG,detBp,((identify A).mp hA).trans conj.symm,wave⟩⟩

#print axioms entry75IntegralWindow
end Q484.JointCrystal
