import Q484.HeightFull.ChosenTowerConjugates
import Q484.HeightFull.MarkedTorsion
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Height Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
noncomputable section
variable {L F : Type} [Field L] [NumberField L] [Algebra L ℂ] [Field F] [Algebra L F]
    {A : AbelianVariety L} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (c g₂ : L) (data : MarkedArchClassical E e s c g₂)
    {N : ℕ} [NeZero N] (σ : F →ₐ[L] ℂ)

variable (k : Fin E.degree)
def chosenDoubleTorsion (N : ℕ) (B : Type) [AddCommGroup B] :
    killedBy N (killedBy N B) ≃+ killedBy N B where
  toFun x := x.val
  invFun y := ⟨y,show N • y = 0 from Subtype.ext y.property⟩
  left_inv x := Subtype.ext rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

variable [CharZero F] (β₀ : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N)
def chosenTowerLabel (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e] (β₀ : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N) :
    killedBy N (killedBy N (E.ambientPoints F)) ≃+ ZMod N × ZMod N :=
  (chosenDoubleTorsion N (E.ambientPoints F)).trans
    ((AddEquiv.ofBijective (torsionProjection N (E.project (Over.mk (fieldSpecMap L F))))
      (markedTorsionBijective E e F N (NeZero.pos N))).trans β₀)

theorem chosenTowerLabel_spec (v : ZMod N × ZMod N) :
    E.project _ ((chosenTowerLabel E e β₀).symm v).val.val = (β₀.symm v).val := by
  let b := (chosenTowerLabel E e β₀).symm v
  have h : β₀ (torsionProjection N (E.project (Over.mk (fieldSpecMap L F))) b.val) = v :=
    (chosenTowerLabel E e β₀).apply_symm_apply v
  exact congrArg Subtype.val (β₀.injective (h.trans (β₀.apply_symm_apply v).symm))
#print axioms chosenTowerLabel_spec
end
end Q484.HeightFull
