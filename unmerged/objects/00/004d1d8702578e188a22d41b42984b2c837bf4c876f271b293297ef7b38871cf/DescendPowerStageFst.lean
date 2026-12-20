import Q484.HeightFull.DescendPowerStage

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false

theorem descendPowerStage_fst {S T : Scheme.{0}} (β : T ⟶ S)
    (I : Type) [Finite I] (Y : Over S) (j : I) :
    (descendPowerStage β I Y).inv.left ≫
      (Pi.π (fun _ : I => (Over.pullback β).obj Y) j).left ≫ pullback.fst Y.hom β =
      pullback.snd β (∏ᶜ fun _ : I => Y).hom ≫ (Pi.π (fun _ : I => Y) j).left := by
  have h : (descendPowerStage β I Y).inv.left ≫
      (descendProducts β I Y).hom.left ≫ pullback.fst (∏ᶜ fun _ : I => Y).hom β =
      pullback.snd β (∏ᶜ fun _ : I => Y).hom := by
    rw [← descendPowerStage_snd, ← Category.assoc]
    rw [← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.id_comp]
  have hπ : ((Over.pullback β).map (Pi.π (fun _ : I => Y) j)).left ≫
      pullback.fst Y.hom β =
      pullback.fst (∏ᶜ fun _ : I => Y).hom β ≫ (Pi.π (fun _ : I => Y) j).left :=
    pullback.lift_fst _ _ _
  rw [← descendProducts_hom_π β I Y j, ← h]
  simp only [Over.comp_left, Category.assoc, hπ]

#print axioms descendPowerStage_fst
end Q484.HeightFull
