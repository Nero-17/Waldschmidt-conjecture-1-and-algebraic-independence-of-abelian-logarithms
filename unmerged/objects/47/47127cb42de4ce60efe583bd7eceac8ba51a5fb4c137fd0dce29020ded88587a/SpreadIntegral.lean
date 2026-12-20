import Q484.HeightFull.SpreadSection
import Q484.HeightFull.GenericModel
import Q484.Division.Fiber

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]

theorem spread_integral_outside (G : Over (Spec (.of K))) [GrpObj G]
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (X₀ : Over (Spec (.of (𝓞 K)))) [LocallyOfFiniteType X₀.hom]
    (g : G.left ⟶ X₀.left)
    (hg : g ≫ X₀.hom = G.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))) :
    ∃ S : Finset ℕ, (∀ l ∈ S, Nat.Prime l) ∧ ∀ l : ℕ, l.Prime → l ∉ S →
      ∀ (H : IntermediateField K Ω) {O : Type} [CommRing O] [IsLocalRing O]
        [CharP (ResidueField O) l] [Algebra O H] [IsFractionRing O H]
        (base : 𝓞 K →+* O), (∀ a : 𝓞 K, algebraMap O H (base a) = algebraMap K H a) →
      let b := Spec.map (CommRingCat.ofHom base)
      let X := (Over.pullback b).obj X₀
      let t := Spec.map (CommRingCat.ofHom (algebraMap O H))
      ∀ [GrpObj X] (e : (Over.pullback (fieldSpecMap K H)).obj G ≅ (Over.pullback t).obj X)
        [IsMonHom e.hom],
        e.hom.left ≫ pullback.fst X.hom t ≫ pullback.fst X₀.hom b =
          pullback.fst G.hom (fieldSpecMap K H) ≫ g →
        ∃ r : integralPoints X, restrictPoints G (fieldPointArrow K Ω) R =
          towerPoints K H Ω G (modelGenericMap G X e r) := by
  have hx : (R.toMul.left ≫ g) ≫ X₀.hom =
      Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) := by
    rw [Category.assoc, hg, ← Category.assoc, Over.w]
    exact Category.id_comp _
  obtain ⟨S, hS, spread⟩ := spread_section_outside X₀ (R.toMul.left ≫ g) hx
  refine ⟨S, hS, ?_⟩
  intro l hl hs H O _ _ _ _ _ base compat b X t _ e _ he
  obtain ⟨y, hy⟩ := spread l hl hs base (algebraMap O H) (algebraMap K H)
    (IsFractionRing.injective O H) compat
  let r : integralPoints X := Additive.ofMul y
  refine ⟨r, ?_⟩
  rw [← level_tower_base H G R]
  apply congrArg (towerPoints K H Ω G)
  let h := genericCompare G X _ _ e (𝟙 _) (fieldSpecMap K H) t
    (Category.id_comp _) (Category.id_comp _)
  let z := restrictPoints G (fieldPointArrow K H) R
  change z = h.symm (restrictPoints X (modelArrow (algebraMap O H)) r)
  apply h.eq_symm_apply.mpr
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [genericCompare_left, Category.assoc, Category.assoc, he, ← Category.assoc,
      pullPoints_fst]
    change (fieldSpecMap K H ≫ R.toMul.left) ≫ g = (t ≫ y.left) ≫ pullback.fst X₀.hom b
    rw [Category.assoc, Category.assoc]
    exact hy.symm
  · exact (Over.w _).trans (Over.w _).symm

end Q484.Height
