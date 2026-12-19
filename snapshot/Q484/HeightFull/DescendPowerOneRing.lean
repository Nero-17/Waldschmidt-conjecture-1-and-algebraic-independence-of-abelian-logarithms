import Q484.HeightFull.ActionRankPi
import Q484.HeightFull.DescendProducts

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem descendPowerOneRing {S T : Scheme.{0}} (β : T ⟶ S)
    (I : Type) [Finite I] (Y : Over S) [GrpObj Y] [IsCommMonObj Y] :
    let F := Over.pullback β
    letI := actionRankPi I Y
    letI := actionRankPi I (F.obj Y)
    (1 : Over.mk (𝟙 _) ⟶ (∏ᶜ fun _ : I => F.obj Y)) ≫ (descendProducts β I Y).hom =
      (Functor.Monoidal.εIso F).hom ≫ F.map (1 : Over.mk (𝟙 _) ⟶ (∏ᶜ fun _ : I => Y)) := by
  let F := Over.pullback β
  letI := actionRankPi I Y
  letI := actionRankPi I (F.obj Y)
  letI : ∀ i, IsMonHom (Pi.π (fun _ : I => Y) i) := actionRankPi_hom I Y
  letI : ∀ i, IsMonHom (Pi.π (fun _ : I => F.obj Y) i) := actionRankPi_hom I (F.obj Y)
  apply (cancel_mono (piComparison F (fun _ : I => Y))).mp
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc, piComparison, Pi.lift_comp_π]
  rw [descendProducts_hom_π, ← F.map_comp, MonObj.one_comp, MonObj.one_comp,
    Functor.map_one, MonObj.comp_one]

#print axioms descendPowerOneRing
end Q484.HeightFull
