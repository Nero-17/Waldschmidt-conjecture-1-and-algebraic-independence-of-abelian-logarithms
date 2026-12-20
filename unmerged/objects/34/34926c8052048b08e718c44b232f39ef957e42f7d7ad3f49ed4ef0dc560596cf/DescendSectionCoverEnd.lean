import Q484.HeightFull.DescendProducts
import Q484.HeightFull.ActionRankLimitBase
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

theorem descendSectionCoverEnd {S T W : Scheme.{0}} {I : Type} [Finite I]
    (β : T ⟶ S) (Y : Over S) (Z : Over W)
    (s : (∏ᶜ fun _ : I => Y).left ⟶ Z.left) (a : S ⟶ W) (c : T ⟶ W)
    (hs : s ≫ Z.hom = (∏ᶜ fun _ : I => Y).hom ≫ a) (h : β ≫ a = c) :
    let b := (descendProducts β I Y).hom.left ≫ pullback.fst (∏ᶜ fun _ : I => Y).hom β ≫ s
    b ≫ Z.hom = (∏ᶜ fun _ : I => (Over.pullback β).obj Y).hom ≫ c := by
  intro b
  have he : (descendProducts β I Y).hom.left ≫ pullback.snd (∏ᶜ fun _ : I => Y).hom β =
      (∏ᶜ fun _ : I => (Over.pullback β).obj Y).hom := Over.w _
  unfold b
  rw [Category.assoc,Category.assoc,hs,← Category.assoc (pullback.fst _ _),
    pullback.condition,Category.assoc,h,← Category.assoc,he]

theorem descendSectionBaseComp {K R : Type} [Field K] [NumberField K] [CommRing R]
    {i m n : actionRankIndex K} (f : R →+* actionRankRing i) (h : i ≤ m) (k : m ≤ n) :
    Spec.map (CommRingCat.ofHom (actionRankTransition k)) ≫
      Spec.map (CommRingCat.ofHom ((actionRankTransition h).comp f)) =
      Spec.map (CommRingCat.ofHom ((actionRankTransition (h.trans k)).comp f)) := by
  rw [← Spec.map_comp, ← actionRankTransition_comp h k]
  rfl

#print axioms descendSectionCoverEnd
#print axioms descendSectionBaseComp
end Q484.HeightFull
