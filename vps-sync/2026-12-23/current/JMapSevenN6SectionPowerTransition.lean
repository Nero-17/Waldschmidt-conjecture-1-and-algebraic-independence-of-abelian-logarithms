import JMapSevenN6SectionBasisBasicOpen
import JMapSevenN6AllSectionCoordinates

open CategoryTheory AlgebraicGeometry
namespace Q484.Projection
open N6Power
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096

theorem n6SectionPowerTransition {X : Scheme.{0}} (L : X.Modules)
    (t h : Γ(L,⊤)) (W : X.Opens) (hw : W ≤ n6SectionStalkOpen L t) :
    let a := (n6SectionBasisEquiv L t W hw).symm (n6SectionValue L h W)
    let V := W ⊓ n6SectionStalkOpen L h
    let hv : V ≤ W := inf_le_left
    let b := X.presheaf.map (homOfLE hv).op a
    V = X.basicOpen a ∧ IsUnit b ∧
      ∀ (M : ℕ) (s : Γ(tensorPower L M,W)),
        X.presheaf.map (homOfLE hv).op (n6SectionQuotient L t M W hw s) =
          b ^ M * n6SectionQuotient L h M V inf_le_right
            ((tensorPower L M).presheaf.map (homOfLE hv).op s) := by
  intro a V hv b
  have eq : V = X.basicOpen a := n6SectionBasisBasicOpen L h t W hw
  have unit (U : X.Opens) (hu : U ≤ W) (he : U = X.basicOpen a) :
      IsUnit (X.presheaf.map (homOfLE hu).op a) := by
    subst U
    exact X.toRingedSpace.isUnit_res_basicOpen a
  refine ⟨eq,unit V hv eq,?_⟩
  intro M s
  have coord : b • n6SectionValue L t V = n6SectionValue L h V := by
    have ht : a • n6SectionValue L t W = n6SectionValue L h W :=
      (n6SectionBasisEquiv L t W hw).apply_symm_apply _
    unfold b
    rw [← n6SectionMul_res,ht,n6SectionValue_res]
  have poweq : n6SectionPowerValue L h M V = b ^ M • n6SectionPowerValue L t M V := by
    unfold n6SectionPowerValue
    rw [← coord]
    simpa using (power L M V).map_smul_univ (fun _ => b) (fun _ => n6SectionValue L t V)
  let sV := (tensorPower L M).presheaf.map (homOfLE hv).op s
  have res := ((n6AllSectionCoordinates L t M W hw).2.2 s).2.2 V hv
  rw [← res]
  apply (n6SectionPowerBijective L t M V (hv.trans hw)).1
  change n6SectionQuotient L t M V (hv.trans hw) sV • n6SectionPowerValue L t M V =
    (b ^ M * n6SectionQuotient L h M V inf_le_right sV) • n6SectionPowerValue L t M V
  rw [n6SectionQuotient_mul,mul_comm (b ^ M),mul_smul,← poweq,n6SectionQuotient_mul]

#print axioms n6SectionPowerTransition
end
end Q484.Projection
