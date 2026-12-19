import Q484.HeightFull.ActionRankPowerIso

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable def descendProducts {S T : Scheme.{0}} (f : T ⟶ S)
    (I : Type) [Finite I] (Y : Over S) :
    (∏ᶜ fun _ : I => (Over.pullback f).obj Y) ≅
      (Over.pullback f).obj (∏ᶜ fun _ : I => Y) :=
  (asIso (piComparison (Over.pullback f) (fun _ : I => Y))).symm

theorem descendProducts_hom_π {S T : Scheme.{0}} (f : T ⟶ S)
    (I : Type) [Finite I] (Y : Over S) (i : I) :
    (descendProducts f I Y).hom ≫ (Over.pullback f).map (Pi.π (fun _ : I => Y) i) =
      Pi.π (fun _ : I => (Over.pullback f).obj Y) i := by
  simp [descendProducts]

theorem descendProducts_iff {R K I : Type} [CommRing R] [Field K] [Algebra R K] [Finite I]
    {X Y : Over (Spec (.of R))} {G B : Over (Spec (.of K))}
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (π : X ⟶ (∏ᶜ fun _ : I => Y))
    (e : G ≅ (Over.pullback (goodOpenSpec R K)).obj X)
    (d : B ≅ (Over.pullback (goodOpenSpec R K)).obj Y) :
    (∀ j, (arrow ≫ Pi.π (fun _ : I => B) j) ≫ d.hom =
      e.hom ≫ (Over.pullback (goodOpenSpec R K)).map (π ≫ Pi.π (fun _ : I => Y) j)) ↔
    arrow ≫ (actionRankPowerIso I d).hom =
      e.hom ≫ (Over.pullback (goodOpenSpec R K)).map π := by
  have proj (i : I) : (actionRankPowerIso I d).inv ≫ Pi.π (fun _ : I => B) i ≫ d.hom =
      (Over.pullback (goodOpenSpec R K)).map (Pi.π (fun _ : I => Y) i) := by
    rw [← actionRankPowerIso_hom_π I d i, Iso.inv_hom_id_assoc]
  constructor
  · intro h
    apply (cancel_mono (actionRankPowerIso I d).inv).mp
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    apply Pi.hom_ext
    intro i
    apply (cancel_mono d.hom).mp
    rw [h i, Functor.map_comp]
    simp only [Category.assoc, proj]
  · intro h i
    rw [Category.assoc, ← actionRankPowerIso_hom_π I d i, ← Category.assoc, h,
      Category.assoc, Functor.map_comp]

#print axioms descendProducts_hom_π
#print axioms descendProducts_iff
end Q484.HeightFull
