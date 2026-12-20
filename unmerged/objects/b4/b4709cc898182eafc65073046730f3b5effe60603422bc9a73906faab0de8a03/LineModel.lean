import Q484.HeightFull.KernelPresentation
import Q484.HeightFull.GenericProjection
import Q484.HeightFull.LineComplement
import Q484.HeightFull.TorusGeneric
import Q484.HeightFull.SpreadIntegral

open CategoryTheory.Limits CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division IntermediateField IsLocalRing IntegralTorus
variable {K Ω I J : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [Finite J]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
  (X₀ : Over (Spec (.of (𝓞 K)))) [LocallyOfFiniteType X₀.hom]
  (g : G.left ⟶ X₀.left) (a : I → (G ⟶ B)) (c : schemeTorus K J ⟶ G)

set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

inductive LineModel (N : ℕ) (H : IntermediateField K Ω) {O : Type} [CommRing O]
    [Algebra O H] (base : 𝓞 K →+* O) : Prop where
  | mk :
    ∀ [GrpObj ((Over.pullback (Spec.map (CommRingCat.ofHom base))).obj X₀)] [IsCommMonObj ((Over.pullback (Spec.map (CommRingCat.ofHom base))).obj X₀)] (Y Z : Over (Spec (.of O))) [GrpObj Y] [IsCommMonObj Y]
      [GrpObj Z] [IsCommMonObj Z] [IsSeparated Y.hom]
      (π : ((Over.pullback (Spec.map (CommRingCat.ofHom base))).obj X₀) ⟶ Z) [IsMonHom π] (pr : I → (Z ⟶ Y)) [∀ s, IsMonHom (pr s)]
      (fan : IsLimit (Fan.mk (f := fun _ : I => Y) Z pr))
      (E L : J → Over Z.left) (zero : ∀ j, Z.left ⟶ (E j).left)
      (hz : ∀ j, zero j ≫ (E j).hom = 𝟙 Z.left)
      (inc : ∀ j, L j ⟶ E j) [∀ j, IsOpenImmersion (inc j).left]
      (complement : ∀ j, Set.range (inc j).left = (Set.range (zero j))ᶜ)
      (lp : ∀ j, Over.mk π.left ⟶ L j)
      (lf : IsLimit (Fan.mk (f := L) (Over.mk π.left) lp))
      (charts : ∀ j, ∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧ LineChart (E j) (zero j) U)
      (incl : schemeTorus O J ⟶ ((Over.pullback (Spec.map (CommRingCat.ofHom base))).obj X₀)) (t : schemeTorus O J ⟶ Over.mk (𝟙 (Spec (.of O))))
      (sq : IsPullback incl t π 1)
      (torusO : (J → Additive Oˣ) →+ integralPoints ((Over.pullback (Spec.map (CommRingCat.ofHom base))).obj X₀))
      (tor : ∀ z, (torusO z).toMul = unitSections O J z ≫ incl)
      (e : (Over.pullback (fieldSpecMap K H)).obj G ≅ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap O H)))).obj ((Over.pullback (Spec.map (CommRingCat.ofHom base))).obj X₀)) [IsMonHom e.hom]
      (d : (Over.pullback (fieldSpecMap K H)).obj B ≅ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap O H)))).obj Y) [IsMonHom d.hom]
      (he : e.hom.left ≫ pullback.fst ((Over.pullback (Spec.map (CommRingCat.ofHom base))).obj X₀).hom (Spec.map (CommRingCat.ofHom (algebraMap O H))) ≫ pullback.fst ((Over.pullback (Spec.map (CommRingCat.ofHom base))).obj X₀)₀.hom (Spec.map (CommRingCat.ofHom base)) =
        pullback.fst G.hom (fieldSpecMap K H) ≫ g)
      (square : ∀ s, (Over.pullback (fieldSpecMap K H)).map (a s) ≫ d.hom =
        e.hom ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap O H)))).map (π ≫ pr s))
      (ct : torusLift K H J ≫ (Over.pullback (fieldSpecMap K H)).map c ≫ e.hom =
        torusLift O H J ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap O H)))).map incl)
      [IsFinite (modelMultiply Y N).left] [Etale (modelMultiply Y N).left],
      LineModel N H base

theorem models_outside_of_lines
    (hg : g ≫ X₀.hom = G.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (i : (J → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω))
    (hi : ∀ z, (i z).toMul = unitPoint K Ω J z ≫ c)
    (hp : ∀ x s, (p x s).toMul = x.toMul ≫ a s)
    (T : Finset ℕ)
    (models : ∀ l : ℕ, l.Prime → l ∉ T → ∀ N : ℕ, ¬ l ∣ N →
      ∀ (H : IntermediateField K Ω) (O : Type) [CommRing O] [IsDomain O]
        [IsDiscreteValuationRing O] [HenselianLocalRing O]
        [IsAlgClosed (ResidueField O)] [CharP (ResidueField O) l]
        [Algebra O H] [IsFractionRing O H] (base : 𝓞 K →+* O),
        (∀ x : 𝓞 K, algebraMap O H (base x) = algebraMap K H (x : K)) →
        LineModel G B X₀ g a c N H base) :
    ∃ S : Finset ℕ, ∀ N, HasModelsOutside G B N R i p S := by
  obtain ⟨S,_,spread⟩ := spread_integral_outside (Ω := Ω) G R X₀ g hg
  refine ⟨T ∪ S, ?_⟩
  intro N l hl hs hn v hv hvl H O ring domain dvr hensel closed char alg frac base compat hm
  obtain ⟨ht,hs'⟩ := not_or.mp (mt Finset.mem_union.mpr hs)
  cases models l hl ht N hn H O base compat with
  | mk Y Z π pr fan E L zero hz inc complement lp lf charts incl t sq torusO tor e d he square ct =>
    obtain ⟨r,integral⟩ := spread l hl hs' H base compat e he
    exact LocalPresentation.from_kernel G B N R i p H _ Y Z π pr fan
      (line_complement_product_sections π E L zero hz inc complement lp lf charts)
      incl t sq torusO tor (modelGenericMap G _ e) (modelGenericMap B Y d)
      (modelGenericMap_projection e d π pr a p hp square)
      (modelGenericMap_toric e c incl ct i hi torusO tor) r integral
      (geometricCompare B Y d Ω) (modelGenericMap_extension B Y d Ω)

end Q484.Height

