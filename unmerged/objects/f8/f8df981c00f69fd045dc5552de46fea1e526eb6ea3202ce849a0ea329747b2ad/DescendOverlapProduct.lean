import Q484.HeightFull.PicTotalCharts
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false

theorem descendOverlapProduct {S T R : Scheme.{0}} (a : S ⟶ R) (b : T ⟶ R)
    (U V : S.Opens) :
    let p := pullback.fst a b
    let W := (p ⁻¹ᵁ U) ⊓ (p ⁻¹ᵁ V)
    IsPullback (p ∣_ (U ⊓ V)) (W.ι ≫ pullback.snd a b)
      ((U ⊓ V : S.Opens).ι ≫ a) b := by
  intro p W
  exact (isPullback_morphismRestrict p (U ⊓ V)).paste_vert (IsPullback.of_hasPullback a b)

#print axioms descendOverlapProduct
end Q484.HeightFull
