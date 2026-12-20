import Q484.HeightFull.DescendProducts

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false

noncomputable def descendPowerStage {S T : Scheme.{0}} (β : T ⟶ S)
    (I : Type) [Finite I] (Y : Over S) :
    (∏ᶜ fun _ : I => (Over.pullback β).obj Y) ≅
      Over.mk (pullback.fst β (∏ᶜ fun _ : I => Y).hom) :=
  descendProducts β I Y ≪≫
    Over.isoMk (pullbackSymmetry (∏ᶜ fun _ : I => Y).hom β) (by
      change (pullbackSymmetry _ _).hom ≫ pullback.fst _ _ = pullback.snd _ _
      simp)

theorem descendPowerStage_snd {S T : Scheme.{0}} (β : T ⟶ S)
    (I : Type) [Finite I] (Y : Over S) :
    (descendPowerStage β I Y).hom.left ≫ pullback.snd β (∏ᶜ fun _ : I => Y).hom =
      (descendProducts β I Y).hom.left ≫ pullback.fst (∏ᶜ fun _ : I => Y).hom β := by
  change ((descendProducts β I Y).hom.left ≫
    (pullbackSymmetry (∏ᶜ fun _ : I => Y).hom β).hom) ≫ _ = _
  rw [Category.assoc]
  simp

#print axioms descendPowerStage_snd
end Q484.HeightFull
