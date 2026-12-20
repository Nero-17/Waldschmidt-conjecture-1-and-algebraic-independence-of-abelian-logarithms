import Q484.JointCrystal.CurveComplexFiber
import Q484.Geometry.Translations
import Q484.HeightFull.VectorOpenPoint
import Q484.HeightFull.LineKernel
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Height
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra K ℂ] (C : AbelianVariety K)
local notation "E" => C.pointsOver ℂ
local notation "H" => schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K))))

theorem actionPointComplement (x : H) :
    ∃ U : C.variety.left.Opens, ∀ y : E, y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U ↔
      y ≠ restrictPoints C.variety (fieldPointArrow K ℂ) x := by
  have hx : x.toMul.left ≫ C.variety.hom = 𝟙 (Spec (CommRingCat.of K)) := Over.w x.toMul
  have : IsClosedImmersion (x.toMul.left ≫ C.variety.hom) := by rw [hx]; change IsClosedImmersion (𝟙 (Spec (CommRingCat.of K))); infer_instance
  have : IsClosedImmersion x.toMul.left := IsClosedImmersion.of_comp x.toMul.left C.variety.hom
  refine ⟨⟨_,(Scheme.Hom.isClosedEmbedding x.toMul.left).isClosed_range.isOpen_compl⟩,?_⟩
  intro y
  change y.toMul.left (⊥ : PrimeSpectrum ℂ) ∉ Set.range x.toMul.left ↔ _
  apply not_congr
  constructor
  · rintro ⟨t,ht⟩
    let g : Spec (.of ℂ) ⟶ C.variety.left := y.toMul.left
    let f : Spec (.of K) ⟶ C.variety.left := x.toMul.left
    obtain ⟨p,_,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := f) _ _ ht.symm
    have : IsDominant (pullback.fst g f) := by
      constructor
      intro z
      exact subset_closure ⟨p, @Subsingleton.elim (PrimeSpectrum ℂ) _ _ _⟩
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    change g = fieldSpecMap K ℂ ≫ f
    have hg : g ≫ C.variety.hom = fieldSpecMap K ℂ := Over.w y.toMul
    have hf : f ≫ C.variety.hom = 𝟙 _ := hx
    apply ext_of_isDominant_of_isSeparated C.variety.hom
      (by rw [hg,Category.assoc,hf,Category.comp_id]) (pullback.fst g f)
    have eq := pullback.condition (f := g) (g := f)
    have hh := congrArg (fun a => a ≫ C.variety.hom) eq
    rw [Category.assoc, Category.assoc, hf, hg, Category.comp_id] at hh
    rw [← Category.assoc,hh]
    exact eq
  · rintro rfl
    exact ⟨fieldSpecMap K ℂ (⊥ : PrimeSpectrum ℂ),rfl⟩

theorem actionTranslationComplex (x : H) (y : E) :
    y.toMul ≫ pointTranslation x = (y + restrictPoints C.variety (fieldPointArrow K ℂ) x).toMul := by
  change (restrictPoints C.variety y.toMul
    (restrictPoints C.variety (lineBase C.variety) x + Additive.ofMul (𝟙 C.variety))).toMul = _
  rw [map_add,add_comm y]
  have hx : restrictPoints C.variety y.toMul (restrictPoints C.variety (lineBase C.variety) x) =
      restrictPoints C.variety (fieldPointArrow K ℂ) x := by
    apply Additive.toMul.injective
    change y.toMul ≫ lineBase C.variety ≫ x.toMul = fieldPointArrow K ℂ ≫ x.toMul
    rw [← Category.assoc,lineBase_unique (y.toMul ≫ lineBase C.variety) (fieldPointArrow K ℂ)]
  rw [hx,show restrictPoints C.variety y.toMul (Additive.ofMul (𝟙 C.variety)) = y from
    congrArg Additive.ofMul (Category.comp_id y.toMul)]

#print axioms actionPointComplement
#print axioms actionTranslationComplex
end Q484.HeightFull
