import Q484.HeightFull.ActionRankPi
import Q484.HeightFull.ActionRankPowerIso

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open Q484.Height
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem descendPowerOne {R K : Type} [CommRing R] [Field K] [Algebra R K]
    (I : Type) [Finite I] {Y : Over (Spec (.of R))} {B : Over (Spec (.of K))}
    [GrpObj Y] [IsCommMonObj Y] [GrpObj B]
    [GrpObj (∏ᶜ fun _ : I => B)] [∀ i, IsMonHom (Pi.π (fun _ : I => B) i)]
    (d : B ≅ (Over.pullback (goodOpenSpec R K)).obj Y) [IsMonHom d.hom] :
    letI := actionRankPi I Y
    let F := Over.pullback (goodOpenSpec R K)
    (1 : Over.mk (𝟙 _) ⟶ (∏ᶜ fun _ : I => B)) ≫ (actionRankPowerIso I d).hom =
      (Functor.Monoidal.εIso F).hom ≫ F.map (1 : Over.mk (𝟙 _) ⟶ (∏ᶜ fun _ : I => Y)) := by
  letI := actionRankPi I Y
  letI : ∀ i, IsMonHom (Pi.π (fun _ : I => Y) i) := actionRankPi_hom I Y
  let F := Over.pullback (goodOpenSpec R K)
  apply (cancel_mono (piComparison F (fun _ : I => Y))).mp
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc, piComparison, Pi.lift_comp_π]
  rw [actionRankPowerIso_hom_π, ← F.map_comp, ← Category.assoc,
    MonObj.one_comp, MonObj.one_comp, MonObj.one_comp, Functor.map_one, MonObj.comp_one]

#print axioms descendPowerOne
end Q484.HeightFull
