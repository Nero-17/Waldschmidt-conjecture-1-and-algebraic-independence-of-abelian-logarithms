import Q484.CrystalFull.TransportIntegralLineUnique
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

theorem TransportIntegralAction.read
    {F : Type} [Field F] [CharZero F] [DecidableEq F] {O : ValuationSubring F}
    [DecidableEq (ResidueField O)] {ι : F →+* K} {α : O →+* traceTransportBall K} [IsLocalHom α]
    {Y : WeierstrassCurve (ResidueField O)} [Y.IsElliptic] {ψ : AddMonoid.End Y.toAffine.Point}
    {Z : WeierstrassCurve (traceTransportBall K)} {A : Matrix (Fin 2) (Fin 2) K}
    (act : TransportIntegralAction O ι α Y ψ Z A)
    (hz : Z.map (residue _) = Y.map (ResidueField.map α))
    {L M : IntermediateField ℚ F}
    {V : WeierstrassCurve (integralPart O.toSubring L)}
    {v : VariableChange (integralPart O.toSubring L)}
    {Q d : (Matrix (Fin 2) (Fin 2) M)ˣ}
    (left : TransportIntegralLine O L M Y ψ V v Q d)
    (x : K) (hx : x ≠ 0) (small : ‖x‖ < 1) :
    let j := (integralPart O.toSubring L).subtype
    let H := (v.map j • V.map j).map α
    ∀ C : Matrix (Fin 2) (Fin 2) K, TransportLineIntrinsic Z H C →
      C.det = 1 ∧ ((d * Q * d⁻¹).val.map M.val).map ι * C = C * A := by
  intro j H C hc
  obtain ⟨B,hb,det,eq⟩ := act left
  rw [hc.unique hb (hz.trans (left.reduction α).1.symm) x hx small]
  exact ⟨det,eq⟩
#print axioms TransportIntegralAction.read
end Q484.Crystal
