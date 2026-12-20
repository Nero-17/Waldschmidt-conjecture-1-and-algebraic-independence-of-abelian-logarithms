import Q484.HeightFull.GoodOpenCoherence
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]
  {Y : Over (Spec (.of R))} {B : Over (Spec (.of K))}

noncomputable def actionRankPowerIso (I : Type) [Finite I]
    (d : B ≅ (Over.pullback (goodOpenSpec R K)).obj Y) :
    (∏ᶜ fun _ : I => B) ≅ (Over.pullback (goodOpenSpec R K)).obj (∏ᶜ fun _ : I => Y) :=
  Pi.mapIso (fun _ : I => d) ≪≫
    (asIso (piComparison (Over.pullback (goodOpenSpec R K)) (fun _ : I => Y))).symm

theorem actionRankPowerIso_hom_π (I : Type) [Finite I]
    (d : B ≅ (Over.pullback (goodOpenSpec R K)).obj Y) (i : I) :
    (actionRankPowerIso I d).hom ≫
      (Over.pullback (goodOpenSpec R K)).map (Pi.π (fun _ : I => Y) i) =
      Pi.π (fun _ : I => B) i ≫ d.hom := by
  simp [actionRankPowerIso]

#print axioms actionRankPowerIso
#print axioms actionRankPowerIso_hom_π
end Q484.HeightFull
