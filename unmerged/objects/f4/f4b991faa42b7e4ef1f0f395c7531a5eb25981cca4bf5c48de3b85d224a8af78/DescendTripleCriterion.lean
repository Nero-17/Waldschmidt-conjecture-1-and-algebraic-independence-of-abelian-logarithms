import Q484.HeightFull.DescendProductAtlas
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {P S : Scheme.{0}} (p : P ⟶ S) {J : Type} (U : J → S.Opens)

variable (t : ∀ i j, (descendDouble p U i j).toScheme ⟶ (descendDouble p U j i).toScheme)
theorem descendTripleCriterion (i j k : J)
    (u : pullback (descendDouble p U i j).ι (descendDouble p U i k).ι ⟶
      (descendDouble p U j k).toScheme)
    (hu : u ≫ (descendDouble p U j k).ι =
      pullback.fst _ _ ≫ t i j ≫ (descendDouble p U j i).ι)
    (hv : u ≫ t j k ≫ (descendDouble p U k j).ι =
      pullback.snd _ _ ≫ t i k ≫ (descendDouble p U k i).ι)
    {W : Scheme.{0}}
    (a : W ⟶ (descendDouble p U i j).toScheme)
    (b : W ⟶ (descendDouble p U i k).toScheme)
    (c : W ⟶ (descendDouble p U j k).toScheme)
    (h : a ≫ (descendDouble p U i j).ι = b ≫ (descendDouble p U i k).ι)
    (hc : c ≫ (descendDouble p U j k).ι = a ≫ t i j ≫ (descendDouble p U j i).ι) :
    c ≫ t j k ≫ (descendDouble p U k j).ι = b ≫ t i k ≫ (descendDouble p U k i).ι := by
  have he : c = pullback.lift a b h ≫ u := by
    rw [← cancel_mono (descendDouble p U j k).ι,Category.assoc,hu,pullback.lift_fst_assoc,hc]
  rw [he,Category.assoc,hv,pullback.lift_snd_assoc]

#print axioms descendTripleCriterion
end
end Q484.HeightFull
