import Q484.HeightFull.DescendProductAtlas
import Q484.HeightFull.DescendActionUnique
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {R S T D P B : Scheme.{0}} (β : S ⟶ R) (z : T ⟶ R) (v : D ⟶ R)
  (u : B ⟶ S) (s : B ⟶ T) (p : P ⟶ B) (q : P ⟶ D)
  {I : Type} (V : I → T.Opens)

theorem descendOpenAction (h : s ≫ z = u ≫ β) (hp : IsPullback p q (s ≫ z) v)
    (i j : I) :
    let U := fun a => s ⁻¹ᵁ V a
    let A := V j ⊓ V i
    ∀ d : pullback β (descendStageX z v A) ⟶ pullback β (descendStageX z v A),
      d ≫ pullback.fst β _ = pullback.fst β _ →
      ∃ t : (descendDouble p U i j).toScheme ⟶ (descendDouble p U j i).toScheme,
        t ≫ (descendDouble p U j i).ι ≫ p = (descendDouble p U i j).ι ≫ p ∧
        ∀ {W : Scheme.{0}} (a : W ⟶ (descendDouble p U i j).toScheme),
          let f := a ≫ (descendDouble p U i j).ι
          descendActionGraph β z v A d (f ≫ p ≫ u) (f ≫ p ≫ s) (f ≫ q)
            (a ≫ t ≫ (descendDouble p U j i).ι ≫ q) := by
  intro U A d hd
  let f := (descendDouble p U i j).ι
  have hr : (f ≫ p ≫ s) ≫ z = (f ≫ p ≫ u) ≫ β := by simp only [Category.assoc,h]
  have hq : (f ≫ q) ≫ v = (f ≫ p ≫ u) ≫ β := by
    rw [Category.assoc,← hp.w,h,Category.assoc,Category.assoc]
  have hl : Set.range (f ≫ p ≫ s) ⊆ Set.range A.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    exact ⟨x.property.2,x.property.1⟩
  obtain ⟨y,⟨g,hg,hs,hx,hy⟩,hv⟩ := descendActionTotal β z v A d _ _ hd hr
    (IsOpenImmersion.lift _ _ hl) (IsOpenImmersion.lift_fac _ _ hl) _ hq
  have hw : (f ≫ p) ≫ s ≫ z = y ≫ v := by rw [Category.assoc,h,hv,Category.assoc,Category.assoc]
  let b := hp.lift (f ≫ p) y hw
  have hb : b ≫ p = f ≫ p := hp.lift_fst _ _ _
  have hb' : b ≫ q = y := hp.lift_snd _ _ _
  have ht : Set.range b ⊆ Set.range (descendDouble p U j i).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    change (b ≫ p) x ∈ U j ∧ (b ≫ p) x ∈ U i
    rw [hb]
    exact ⟨x.property.2,x.property.1⟩
  let t := IsOpenImmersion.lift _ _ ht
  have ht' : t ≫ (descendDouble p U j i).ι = b := IsOpenImmersion.lift_fac _ _ _
  refine ⟨t,by rw [← Category.assoc,ht',hb],?_⟩
  intro W a
  refine ⟨a ≫ g,?_,?_,?_,?_⟩
  · rw [Category.assoc,hg,Category.assoc]
  · rw [Category.assoc,hs,Category.assoc]
  · rw [Category.assoc,hx,Category.assoc]
  · rw [Category.assoc,hy,← Category.assoc t,ht',hb']

#print axioms descendOpenAction
end Q484.HeightFull
