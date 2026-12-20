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

theorem descendGlueCompare {T W R : Scheme.{0}} (q : P ⟶ T)
    {r : S ⟶ R} {v : T ⟶ R} (hp : IsPullback p q r v)
    (i j : J) (a : W ⟶ (descendPatch p U i).toScheme)
    (b : W ⟶ (descendPatch p U j).toScheme)
    (h : a ≫ (descendPatch p U i).ι ≫ p = b ≫ (descendPatch p U j).ι ≫ p) :
    let D := (descendProductAtlas p U t overBase diagonal inverse law).glue
    ∃ l : W ⟶ (descendDouble p U i j).toScheme,
      l ≫ (descendDouble p U i j).ι = a ≫ (descendPatch p U i).ι ∧
      (a ≫ D.ι i = b ≫ D.ι j ↔
        l ≫ t i j ≫ (descendDouble p U j i).ι ≫ q = b ≫ (descendPatch p U j).ι ≫ q) := by
  intro D
  have hl : Set.range (a ≫ (descendPatch p U i).ι) ⊆ Set.range (descendDouble p U i j).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    refine ⟨(a x).property,?_⟩
    change (a ≫ (descendPatch p U i).ι ≫ p) x ∈ U j
    rw [h]
    exact (b x).property
  let l := IsOpenImmersion.lift _ _ hl
  have he : l ≫ (descendDouble p U i j).ι = a ≫ (descendPatch p U i).ι :=
    IsOpenImmersion.lift_fac _ _ _
  have hf : l ≫ D.f i j = a := by
    apply (cancel_mono (descendPatch p U i).ι).mp
    change (l ≫ descendOpenFirstMap _ _) ≫ _ = _
    rw [Category.assoc,descendOpenFirstMap_ι]
    exact he
  let y := l ≫ t i j ≫ descendOpenFirstMap (descendPatch p U j) (descendPatch p U i)
  have hy : a ≫ D.ι i = y ≫ D.ι j := by
    rw [← hf,Category.assoc,← D.glue_condition]
    unfold y
    rw [Category.assoc,Category.assoc]
    rfl
  have hw : y ≫ (descendPatch p U j).ι = l ≫ t i j ≫ (descendDouble p U j i).ι := by
    unfold y
    rw [Category.assoc,Category.assoc,descendOpenFirstMap_ι]
  have hb : (y ≫ (descendPatch p U j).ι) ≫ p = (b ≫ (descendPatch p U j).ι) ≫ p := by
    rw [hw,Category.assoc,Category.assoc,overBase,← Category.assoc,he,
      Category.assoc,Category.assoc,h]
  refine ⟨l,he,?_⟩
  rw [hy,cancel_mono]
  constructor
  · intro e
    rw [← Category.assoc (t i j),← Category.assoc l,← hw,e,Category.assoc]
  · intro e
    apply (cancel_mono (descendPatch p U j).ι).mp
    apply hp.hom_ext hb
    rw [hw,Category.assoc,Category.assoc,Category.assoc,e]

#print axioms descendGlueCompare
end
end Q484.HeightFull
