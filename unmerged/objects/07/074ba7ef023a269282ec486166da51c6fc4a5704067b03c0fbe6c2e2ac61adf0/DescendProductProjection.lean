import Q484.HeightFull.DescendOverlap
import Q484.HeightFull.DescendProductAtlas

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {P S : Scheme.{0}} (p : P ⟶ S) {J : Type} (U : J → S.Opens)

variable (t : ∀ i j, (descendDouble p U i j).toScheme ⟶ (descendDouble p U j i).toScheme)
  (overBase : ∀ i j, t i j ≫ (descendDouble p U j i).ι ≫ p =
    (descendDouble p U i j).ι ≫ p)
  (diagonal : ∀ i, t i i = 𝟙 _)
  (inverse : ∀ i j, t i j ≫ t j i = 𝟙 _)
  (law : ∀ {W : Scheme.{0}} (i j k : J)
    (a : W ⟶ (descendDouble p U i j).toScheme)
    (b : W ⟶ (descendDouble p U i k).toScheme)
    (c : W ⟶ (descendDouble p U j k).toScheme),
    a ≫ (descendDouble p U i j).ι = b ≫ (descendDouble p U i k).ι →
    c ≫ (descendDouble p U j k).ι = a ≫ t i j ≫ (descendDouble p U j i).ι →
    c ≫ t j k ≫ (descendDouble p U k j).ι = b ≫ t i k ≫ (descendDouble p U k i).ι)

include overBase in
theorem descendProjectionCompatible (i j : J) :
    descendOpenFirstMap (descendPatch p U i) (descendPatch p U j) ≫ (p ∣_ U i) ≫ (U i).ι =
      (t i j ≫ descendOpenFirstMap (descendPatch p U j) (descendPatch p U i)) ≫
        (p ∣_ U j) ≫ (U j).ι := by
  rw [morphismRestrict_ι,morphismRestrict_ι,Category.assoc,
    ← Category.assoc,descendOpenFirstMap_ι,
    ← Category.assoc (descendOpenFirstMap _ _),descendOpenFirstMap_ι]
  exact (overBase i j).symm

theorem descendProductProjection :
    let D := (descendProductAtlas p U t overBase diagonal inverse law).glue
    ∃ q : D.glued ⟶ S, ∀ i : J, IsPullback (p ∣_ U i) (D.ι i) (U i).ι q := by
  let D := (descendProductAtlas p U t overBase diagonal inverse law).glue
  let proj := fun i : J => p ∣_ U i
  exact ⟨picTotalProjection D U proj (descendProjectionCompatible p U t overBase),
    picTotalChart D U proj (descendProjectionCompatible p U t overBase)
      (fun i j => descendOverlap p (U i) (U j))⟩

#print axioms descendProductProjection
end
end Q484.HeightFull

