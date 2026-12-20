import Q484.JointCrystal.Entry75LineMarked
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

def entry75LineWindow
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    [Algebra.IsAlgebraic ℚ F] [Algebra F K] [IsScalarTower ℚ F K] [IsAlgClosed K]
    (O : ValuationSubring F) (α : O →+* traceTransportBall K)
    (H : WeierstrassCurve O) (v : VariableChange O)
    (E : WeierstrassCurve F) [E.IsElliptic] (a : AddMonoid.End E.toAffine.Point)
    (cohom : Module.End F (transportH1 E)) (d b : ℕ) (Q : Matrix (Fin 2) (Fin 2) F) : Prop :=
    let w := v.map (algebraMap O F)
    let ι := algebraMap F K
    ∀ Y₃ : WeierstrassCurve (traceTransportBall K), [Y₃.IsElliptic] →
      Y₃.map (residue _) = ((v • H).map α).map (residue _) →
      ∃ G, TransportLineIntrinsic Y₃ ((v • H).map α) G ∧
        (∀ G', TransportLineIntrinsic Y₃ ((v • H).map α) G' → G' = G) ∧ G.det = 1 ∧
        let Bp := (!![(↑w.u⁻¹:F),0;0,(w.u:F)] : Matrix (Fin 2) (Fin 2) F).map ι * G
        Bp.det = 1 ∧ Bp⁻¹ * Q.map ι * Bp = G⁻¹ *
          (!![(w.u:F),0;0,(↑w.u⁻¹:F)] * Q * !![(↑w.u⁻¹:F),0;0,(w.u:F)]).map ι * G ∧
        entry75WaveWindow E a cohom d b Q p Bp

theorem entry75LineWindowOfActual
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
    entry75LineWindow (p:=p) O α H v E a cohom d b Q := by
  subst E
  unfold entry75LineWindow
  intro w ι Y₃ good hy
  obtain ⟨G,hG,det⟩ := entry75LineMarked hπ O ι α hvα Y ψ rat ne H v D hd hv f hf
    a T ga Q hQ red sur spec powers Y₃ hy
  have hp : (p:K) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hs : ‖(p:K)‖ < 1 := by
    rw [hπ]
    have hgt : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    exact (div_lt_iff₀ (zero_lt_one.trans hgt)).2 (by simpa using hgt)
  let M : Matrix (Fin 2) (Fin 2) F := !![(w.u:F),0;0,(↑w.u⁻¹:F)]
  let N : Matrix (Fin 2) (Fin 2) F := !![(↑w.u⁻¹:F),0;0,(w.u:F)]
  have nm : N * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N,M,Matrix.mul_apply,Fin.sum_univ_two]
  have eq : M * Q * N * M = M * Q := by rw [Matrix.mul_assoc,nm,Matrix.mul_one]
  have gauge := entry75TargetGauge ι w.u (M * Q * N) Q G eq det
  exact ⟨G,hG,fun G' h => h.unique hG hy (p:K) hp hs,det,gauge.1,gauge.2,
    entry75WaveWindowOfActual _ a cohom d b Q p _ gauge.1 out⟩

#print axioms entry75LineWindowOfActual
end Q484.JointCrystal
