import Q484.JointCrystal.Entry75LineWindow
import Q484.JointCrystal.Entry75LineReduction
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

theorem entry75LineOnModel
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    [Algebra.IsAlgebraic ℚ F] [Algebra F K] [IsScalarTower ℚ F K] [IsAlgClosed K]
    (O : ValuationSubring F) (α : O →+* traceTransportBall K)
    (H : WeierstrassCurve O) (v : VariableChange O)
    (E : WeierstrassCurve F) [E.IsElliptic] (a : AddMonoid.End E.toAffine.Point)
    (cohom : Module.End F (transportH1 E)) (d b : ℕ) (Q : Matrix (Fin 2) (Fin 2) F)
    [IsLocalHom α] (D Y : WeierstrassCurve (ResidueField O))
    (hd : H.map (residue O) = D) (hv : v.map (residue O) • D = Y)
    (W : WeierstrassCurve O) [W.IsElliptic] (hw : W.map (residue O) = Y)
    (win : entry75LineWindow (p:=p) O α H v E a cohom d b Q) :
    let w := v.map (algebraMap O F)
    let ι := algebraMap F K
      ∃ G, TransportLineIntrinsic (W.map α) ((v • H).map α) G ∧
        (∀ G', TransportLineIntrinsic (W.map α) ((v • H).map α) G' → G' = G) ∧ G.det = 1 ∧
        let Bp := (!![(↑w.u⁻¹:F),0;0,(w.u:F)] : Matrix (Fin 2) (Fin 2) F).map ι * G
        Bp.det = 1 ∧ Bp⁻¹ * Q.map ι * Bp = G⁻¹ *
          (!![(w.u:F),0;0,(↑w.u⁻¹:F)] * Q * !![(↑w.u⁻¹:F),0;0,(w.u:F)]).map ι * G ∧
        entry75WaveWindow E a cohom d b Q p Bp := by
  exact win (W.map α) (entry75LineReduction O α H v D Y hd hv W hw)

#print axioms entry75LineOnModel
end Q484.JointCrystal
