import Q484.HeightFull.GoodOpenBase
import Q484.HeightFull.GoodOpenGroup
import Q484.HeightFull.LineModel

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits NumberField IsLocalRing
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division IntegralTorus

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
variable {K Ω I J : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [Finite J]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
  (X : Over (Spec (.of (𝓞 K)))) [LocallyOfFiniteType X.hom]
  (g : G.left ⟶ X.left) (a : I → (G ⟶ B)) (c : schemeTorus K J ⟶ G)

noncomputable abbrev openSpecMap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :=
  Spec.map (CommRingCat.ofHom f)

theorem openSpecMap_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} {b : S →+* T} {d : R →+* T} (h : b.comp f = d) :
    openSpecMap b ≫ openSpecMap f = openSpecMap d := by
  unfold openSpecMap
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext h)

omit [Finite J] [IsCommMonObj G] [IsCommMonObj B] [LocallyOfFiniteType X.hom] in
theorem line_models_of_good_open (s : 𝓞 K) (hs : s ≠ 0)
    (u : Spec (.of (Localization.Away s)) ⟶ Spec (.of (𝓞 K)))
    (hu : u = openSpecMap (algebraMap (𝓞 K) (Localization.Away s)))
    [GrpObj ((Over.pullback u).obj X)] [IsCommMonObj ((Over.pullback u).obj X)]
    (data : ∀ (N : ℕ) (H : IntermediateField K Ω) (O : Type) [CommRing O] [IsDomain O]
      [IsDiscreteValuationRing O] [HenselianLocalRing O] [IsAlgClosed (ResidueField O)]
      [Algebra O H] [IsFractionRing O H] (base : 𝓞 K →+* O), IsUnit (N : O) →
      ∀ (b : Localization.Away s →+* O) (h : openSpecMap b ≫ u = openSpecMap base),
      openSpecMap (algebraMap O H) ≫ openSpecMap b =
        openSpecMap (algebraMap K H) ≫ openSpecMap (goodOpenGeneric s hs) →
      let e := goodOpenIso X u (openSpecMap b) (openSpecMap base) h
      letI := GrpObj.ofIso e
      IsCommMonObj ((Over.pullback (openSpecMap base)).obj X) → IsMonHom e.hom →
      e.hom.left ≫ pullback.fst X.hom (openSpecMap base) =
        pullback.fst ((Over.pullback u).obj X).hom (openSpecMap b) ≫ pullback.fst X.hom u →
      LineModel G B X g a c N H base) :
    ∃ T : Finset ℕ, ∀ l : ℕ, l.Prime → l ∉ T → ∀ N : ℕ, ¬ l ∣ N →
      ∀ (H : IntermediateField K Ω) (O : Type) [CommRing O] [IsDomain O]
        [IsDiscreteValuationRing O] [HenselianLocalRing O]
        [IsAlgClosed (ResidueField O)] [CharP (ResidueField O) l]
        [Algebra O H] [IsFractionRing O H] (base : 𝓞 K →+* O),
        (∀ x : 𝓞 K, algebraMap O H (base x) = algebraMap K H (x : K)) →
        LineModel G B X g a c N H base := by
  obtain ⟨T, _, good⟩ := good_open_units s hs
  refine ⟨T, ?_⟩
  intro l hl ht N hn H O _ _ _ _ _ _ _ _ base compat
  obtain ⟨b, ⟨hb, hj⟩, _⟩ := good_open_factor s hs base (good l hl ht base)
    (algebraMap O H) (algebraMap K H) compat
  have h : openSpecMap b ≫ u = openSpecMap base := by rw [hu]; exact openSpecMap_comp hb
  have hN : IsUnit (N : O) := by
    by_contra hnu
    have hz := (residue_eq_zero_iff (R := O) (x := (N : O))).mpr hnu
    rw [map_natCast, CharP.cast_eq_zero_iff (ResidueField O) l] at hz
    exact hn hz
  have hj' : openSpecMap (algebraMap O H) ≫ openSpecMap b =
      openSpecMap (algebraMap K H) ≫ openSpecMap (goodOpenGeneric s hs) :=
    (openSpecMap_comp hj).trans (openSpecMap_comp rfl).symm
  have hc := goodOpenGroup X u (openSpecMap b) (openSpecMap base) h
  exact data N H O base hN b h hj' hc.1 hc.2 (goodOpenIso_fst X u _ _ h)

end Q484.Height
