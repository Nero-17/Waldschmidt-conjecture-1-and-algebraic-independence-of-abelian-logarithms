import N9FWRepresentedGroup
import N9FWPointComparison
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 600000
variable {K L : Type} [Field K] [Field L] (A : AbelianVariety K)
    (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)

theorem fwPowerActual :
    letI : GrpObj (fwRepresentedBase A s k) := fwRepresentedGroup A s k
    letI : IsCommMonObj (fwRepresentedBase A s k) := fwRepresentedComm A s k
    let e := (fwPointEquiv A s k).symm.trans (fwProductEquiv A s k)
    e 1 = 1 ∧ (∀ x y, e (x*y) = e x * e y) ∧ (∀ x, e x⁻¹ = (e x)⁻¹) ∧
    (∀ x (N : ℕ), e (x^N) = (e x)^N) ∧
    ∀ (N : ℕ) u, (fwPointEquiv A s k u)^N =
      fwPointEquiv A s k (fwProductPow A s k N u) := by
  letI : GrpObj (fwRepresentedBase A s k) := fwRepresentedGroup A s k
  letI : IsCommMonObj (fwRepresentedBase A s k) := fwRepresentedComm A s k
  apply fwRepresentedPointComparison A s k
  intro T
  have identify : fwRepresentedCoordinates A s k T = ⇑(fwTestEquiv A s k T) := by
    funext x i
    apply Over.OverMorphism.ext
    exact (fwTestEquiv_left A s k T x i).symm
  rw [identify]
  exact fwTestGroupLaws A s k T

#print axioms fwPowerActual
end
end Q484.Local
