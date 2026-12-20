import Q484.SingleCrystal.WindowTransportRow
import Q484.CrystalFull.TransportIntegralRead
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

theorem TransportIntegralAction.windowRow
    {F : Type} [Field F] [CharZero F] [DecidableEq F] {O : ValuationSubring F}
    [DecidableEq (ResidueField O)] [Algebra F K] {α : O →+* traceTransportBall K} [IsLocalHom α]
    {Y : WeierstrassCurve (ResidueField O)} [Y.IsElliptic] {ψ : AddMonoid.End Y.toAffine.Point}
    {Z : WeierstrassCurve (traceTransportBall K)} {A : Matrix (Fin 2) (Fin 2) K}
    (act : TransportIntegralAction O (algebraMap F K) α Y ψ Z A)
    (hz : Z.map (residue _) = Y.map (ResidueField.map α))
    {L M : IntermediateField ℚ F}
    {V : WeierstrassCurve (integralPart O.toSubring L)}
    {v : VariableChange (integralPart O.toSubring L)}
    {Q d : (Matrix (Fin 2) (Fin 2) M)ˣ}
    (left : TransportIntegralLine O L M Y ψ V v Q d)
    (x : K) (hx : x ≠ 0) (small : ‖x‖ < 1)
    {N : Type} [AddCommGroup N] [Module K N] (s : Module.Basis (Fin 2) K N)
    (a : ℤ) (ht : A.transpose.trace = (a : K)) (hd : A.transpose.det = (p : K)) :
    let j := (integralPart O.toSubring L).subtype
    let H := (v.map j • V.map j).map α
    let P₀ := (d * Q * d⁻¹).val.map M.val
    ∀ C : Matrix (Fin 2) (Fin 2) K, TransportLineIntrinsic Z H C →
      C.det = 1 ∧ P₀.map (algebraMap F K) * C =
        C * LinearMap.toMatrix s s (Q484.JointCrystal.windowTransportEnd s A) ∧
      P₀.trace = (a : F) ∧ P₀.det = (p : F) := by
  intro j H P₀ C hc
  exact Q484.JointCrystal.windowTransportRow s P₀ C A a p
    (act.read hz left x hx small C hc) ht hd

#print axioms TransportIntegralAction.windowRow
end Q484.Crystal
