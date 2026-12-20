import Q484.JointCrystal.Entry75ThirdMarked
import Q484.JointCrystal.Entry75WaveWindow
import Q484.JointCrystal.Entry75TargetGauge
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

def entry75ThirdWindow
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    [Algebra.IsAlgebraic ℚ F] [Algebra F K] [IsScalarTower ℚ F K] [IsAlgClosed K]
    (O : ValuationSubring F) (α : O →+* traceTransportBall K)
    (H : WeierstrassCurve O) (v : VariableChange O)
    (E : WeierstrassCurve F) [E.IsElliptic] (a : AddMonoid.End E.toAffine.Point)
    (cohom : Module.End F (transportH1 E)) (d b : ℕ) (Q : Matrix (Fin 2) (Fin 2) F) : Prop :=
    let w := v.map (algebraMap O F)
    let ι := algebraMap F K
    ∃ (P₀ : Matrix (Fin 2) (Fin 2) F),
      P₀ * !![(w.u:F),0;0,(↑w.u⁻¹:F)] = !![(w.u:F),0;0,(↑w.u⁻¹:F)] * Q ∧
      ∃ c : O, ∀ Y₂ : WeierstrassCurve (traceTransportBall K),
      Y₂.map (residue _) = ((transportVertical c • (v • H)).map α).map (residue _) →
      ∃ G, entry75ThirdFrame (p:=p) O ι α (v • H) c Y₂ P₀ P₀ G ∧ G.det = 1 ∧
        let Bp := (!![(↑w.u⁻¹:F),0;0,(w.u:F)] : Matrix (Fin 2) (Fin 2) F).map ι * G
        Bp.det = 1 ∧ Bp⁻¹ * Q.map ι * Bp = G⁻¹ * P₀.map ι * G ∧
        entry75WaveWindow E a cohom d b Q p Bp
theorem entry75ThirdWindowOfActual
    (hπ : ‖(p:K)‖ = 1/(p:ℝ))
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    (O : ValuationSubring F)
    [CharP (ResidueField O) p] [Algebra (ZMod p) (ResidueField O)]
    [Algebra.IsAlgebraic (ZMod p) (ResidueField O)]
    [Algebra.IsAlgebraic ℚ F] [Algebra F K] [IsScalarTower ℚ F K] [IsAlgClosed K] (α : O →+* traceTransportBall K)
    (hvα : (traceTransportBall K).subtype.comp α = (algebraMap F K).comp (algebraMap O F))
    [IsLocalHom α] [DecidableEq (ResidueField O)] [Infinite (ResidueField O)]
    (Y : WeierstrassCurve (ResidueField O)) [Y.IsElliptic]
    (ψ : AddMonoid.End Y.toAffine.Point) (rat : TraceRationalMap ψ) (ne : ψ ≠ 0)
    (H : WeierstrassCurve O) [H.IsElliptic] (v : VariableChange O)
    (D : WeierstrassCurve (ResidueField O)) [D.IsElliptic]
    (hd : H.map (residue O) = D) (hv : v.map (residue O) • D = Y)
    (f : D.toAffine.Point ≃+ Y.toAffine.Point)
    (hf : ∀ x : D.toAffine.Point, x ≠ 0 →
      affineCoords Y.toAffine (f x) false = traceChangeX (v.map (residue O)) (affineCoords D.toAffine x false) ∧
      affineCoords Y.toAffine (f x) true = traceChangeY (v.map (residue O)) (affineCoords D.toAffine x false)
        (affineCoords D.toAffine x true))
    (E : WeierstrassCurve F) [E.IsElliptic] (he : H.map (algebraMap O F) = E)
    (a : AddMonoid.End E.toAffine.Point) (T : Bool × Bool → MvPolynomial Bool F)
    (ga : represents E T a) (Q : Matrix (Fin 2) (Fin 2) F) (hQ : LiftShortAction E a Q)
    (red : E.toAffine.Point →+ D.toAffine.Point) (sur : Function.Surjective red)
    (spec : TracePointResidue (B := ↥O) O.toSubring.subtype (residue O) E D red)
    (powers : ∀ n : ℕ, ∀ x, f (red ((a ^ n) x)) = (ψ ^ n) (f (red x)))
    (cohom : Module.End F (transportH1 E)) (d b : ℕ)
    (out : entry75ActualWindow E a cohom d b Q p) :
    entry75ThirdWindow (p:=p) O α H v E a cohom d b Q := by
  subst E
  obtain ⟨P₀,hg,c,fr⟩ := entry75ThirdMarked hπ O (algebraMap F K) α hvα Y ψ rat ne H v D hd hv f hf
    a T ga Q hQ red sur spec powers
  refine ⟨P₀,hg,c,?_⟩
  intro Y₂ hy
  obtain ⟨G,hG,det⟩ := fr Y₂ hy
  have gauge := entry75TargetGauge (algebraMap F K) (v.map (algebraMap O F)).u P₀ Q G hg det
  exact ⟨G,hG,det,gauge.1,gauge.2,entry75WaveWindowOfActual _ a cohom d b Q p _ gauge.1 out⟩

#print axioms entry75ThirdWindowOfActual
end Q484.JointCrystal
