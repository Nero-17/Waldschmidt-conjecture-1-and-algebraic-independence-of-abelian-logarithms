import Q484.HeightFull.DescendOverlapProduct
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false

theorem descendTransportChart {S T R : Scheme.{0}} (a : S ⟶ R) (b : T ⟶ R)
    (U V : S.Opens)
    (d : pullback ((U ⊓ V : S.Opens).ι ≫ a) b ⟶ pullback ((U ⊓ V : S.Opens).ι ≫ a) b)
    (hd : d ≫ pullback.fst _ _ = pullback.fst _ _) :
    let p := pullback.fst a b
    let W := (p ⁻¹ᵁ U) ⊓ (p ⁻¹ᵁ V)
    let Z := (p ⁻¹ᵁ V) ⊓ (p ⁻¹ᵁ U)
    ∃ t : W.toScheme ⟶ Z.toScheme,
      t ≫ Z.ι = (descendOverlapProduct a b U V).isoPullback.hom ≫ d ≫
        (descendOverlapProduct a b U V).isoPullback.inv ≫ W.ι ∧
      t ≫ Z.ι ≫ p = W.ι ≫ p := by
  intro p W Z
  have e : W = Z := inf_comm _ _
  let f := (descendOverlapProduct a b U V).isoPullback
  have hf : f.hom ≫ pullback.fst _ _ = p ∣_ (U ⊓ V) :=
    (descendOverlapProduct a b U V).isoPullback_hom_fst
  have hg : f.inv ≫ (p ∣_ (U ⊓ V)) = pullback.fst _ _ := by
    rw [← hf,Iso.inv_hom_id_assoc]
  refine ⟨(f.hom ≫ d ≫ f.inv) ≫ (pullback a b).homOfLE e.le,?_,?_⟩
  · rw [Category.assoc,Scheme.homOfLE_ι,Category.assoc,Category.assoc]
    rfl
  · have hm : (f.hom ≫ d ≫ f.inv) ≫ (p ∣_ (U ⊓ V)) = p ∣_ (U ⊓ V) := by
      rw [Category.assoc,Category.assoc,hg,hd,hf]
    have hw : W.ι ≫ p = (p ∣_ (U ⊓ V)) ≫ (U ⊓ V : S.Opens).ι :=
      (morphismRestrict_ι p (U ⊓ V)).symm
    rw [← Category.assoc _ Z.ι,Category.assoc _ _ Z.ι,Scheme.homOfLE_ι,
      Category.assoc]
    change (f.hom ≫ d ≫ f.inv) ≫ W.ι ≫ p = W.ι ≫ p
    rw [hw,← Category.assoc,hm]

#print axioms descendTransportChart
end Q484.HeightFull
