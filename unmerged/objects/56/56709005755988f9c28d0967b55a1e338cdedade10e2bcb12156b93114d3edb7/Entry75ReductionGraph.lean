import Q484.CrystalFull.LiftReduction
import Q484.CrystalFull.LiftValuation
import Q484.CrystalFull.LiftChart
import Q484.Crystal.InfPoints

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull IsLocalRing
variable {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (W : WeierstrassCurve B) (E : WeierstrassCurve K) [E.IsElliptic]
    (D : WeierstrassCurve (ResidueField B)) [D.IsElliptic]
    (hE : W.map B.toSubring.subtype = E) (hD : W.map (residue B) = D)
    (α : AddMonoid.End E.toAffine.Point) (β : AddMonoid.End D.toAffine.Point)

include hE hD

theorem entry75ReductionGraph (T : Bool × Bool → MvPolynomial Bool B)
    (ga : represents E (MvPolynomial.map B.toSubring.subtype ∘ T) α)
    (gb : represents D (MvPolynomial.map (residue B) ∘ T) β) :
    ∃ red : E.toAffine.Point →+ D.toAffine.Point,
      TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E D red ∧
      ∀ z, red (α z) = β (red z) := by
  letI : IsAlgClosed (ResidueField B) := trace_residue_closed B
  letI : Infinite D.toAffine.Point := infinite_affine_points D.toAffine
  obtain ⟨red,surj,hr⟩ := trace_valuation_reduction_of_model B W E D hE.symm hD.symm
  have chart := affine_reduction_of_residue (R := ↥B) _ _ E D red hr
  exact ⟨red,hr,reduction_from_graphs (R := ↥B) B.toSubring.subtype Subtype.val_injective
    (residue B) (fun _ => residue_ne_zero_iff_isUnit _ |>.mp) E D red surj chart α β T ga gb⟩

theorem entry75ReductionFractions (P Q : Bool → MvPolynomial Bool B)
    (ga : TraceCommonFormula (B := ↥B) B.toSubring.subtype E E α P Q)
    (gb : TraceCommonFormula (residue B) D D β P Q) :
    ∃ red : E.toAffine.Point →+ D.toAffine.Point,
      TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E D red ∧
      ∀ z, red (α z) = β (red z) :=
  entry75ReductionGraph B W E D hE hD α β _
    (represents_of_common (B := ↥B) B.toSubring.subtype E α P Q ga)
    (represents_of_common (residue B) D β P Q gb)

#print axioms entry75ReductionGraph
#print axioms entry75ReductionFractions
end Q484.JointCrystal

