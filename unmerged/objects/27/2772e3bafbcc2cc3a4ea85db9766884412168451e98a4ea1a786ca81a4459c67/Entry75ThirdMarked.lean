import Q484.CrystalFull.TransportLiftComparisonMarked
import Q484.JointCrystal.Entry75ThirdFrame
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

theorem entry75ThirdMarked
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
    (H : WeierstrassCurve O) [H.IsElliptic] (v : VariableChange O)
    (D : WeierstrassCurve (ResidueField O)) [D.IsElliptic]
    (hd : H.map (residue O) = D) (hv : v.map (residue O) • D = Y)
    (f : D.toAffine.Point ≃+ Y.toAffine.Point)
    (hf : ∀ x : D.toAffine.Point, x ≠ 0 →
      affineCoords Y.toAffine (f x) false = traceChangeX (v.map (residue O)) (affineCoords D.toAffine x false) ∧
      affineCoords Y.toAffine (f x) true = traceChangeY (v.map (residue O)) (affineCoords D.toAffine x false)
        (affineCoords D.toAffine x true)) :
    let E := H.map (algebraMap O F)
    ∀ (a : AddMonoid.End E.toAffine.Point) (T : Bool × Bool → MvPolynomial Bool F),
    represents E T a → ∀ Q, LiftShortAction E a Q →
    ∀ (red : E.toAffine.Point →+ D.toAffine.Point), Function.Surjective red →
    TracePointResidue (B := ↥O) O.toSubring.subtype (residue O) E D red →
    (∀ n : ℕ, ∀ x, f (red ((a ^ n) x)) = (ψ ^ n) (f (red x))) →
    let w := v.map (algebraMap O F)
    ∃ (P₀ : Matrix (Fin 2) (Fin 2) F),
      P₀ * !![(w.u:F),0;0,(↑w.u⁻¹:F)] = !![(w.u:F),0;0,(↑w.u⁻¹:F)] * Q ∧
      ∃ c : O, ∀ Y₂ : WeierstrassCurve (traceTransportBall K),
      Y₂.map (residue _) = ((transportVertical c • (v • H)).map α).map (residue _) →
      ∃ Bp, entry75ThirdFrame (p:=p) O ι α (v • H) c Y₂ P₀ P₀ Bp ∧ Bp.det = 1 := by
  intro E a T ga Q hQ red sur spec powers w
  obtain ⟨P,P',hp,hp',c,h⟩ :=
    transport_lift_comparison_marked hπ O ι α hvα Y ψ rat ne H v D hd hv f hf H v D hd hv f hf
      a T ga Q hQ red sur spec powers a T ga Q hQ red sur spec powers
  let M : Matrix (Fin 2) (Fin 2) F := !![(w.u:F),0;0,(↑w.u⁻¹:F)]
  have unit : IsUnit M.det := by
    simp [M,Matrix.det_fin_two]
  have eq : P' * M = P * M := hp'.trans hp.symm
  have same := congrArg (fun X => X * M⁻¹) eq
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ unit, Matrix.mul_one] at same
  subst P'
  refine ⟨P,hp,c,?_⟩
  intro Y₂ hy
  apply entry75ThirdFrameOfTarget (p:=p) O ι α (v • H) (v • H) c Y₂ P P _ hy
  apply transport_shift_target
  exact transport_shift_comparison O ι α (v • H) (v • H) c (transportVertical (residue O c) • Y)
    P P _ _ {c} ∅ (h ∅)

#print axioms entry75ThirdMarked
end Q484.JointCrystal
