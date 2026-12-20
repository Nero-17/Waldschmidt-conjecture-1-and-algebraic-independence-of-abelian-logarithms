import Q484.HeightFull.ActionSpreadCompare
import Q484.HeightFull.GoodOpenOutside
import Q484.HeightFull.GoodOpenFixed
import Q484.HeightFull.GoodLineCanonical
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits NumberField IsLocalRing
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division IntegralTorus
set_option maxHeartbeats 8000000
set_option maxRecDepth 7000
set_option backward.isDefEq.respectTransparency false

variable {R I J K Ω : Type} [CommRing R] [Field K] [NumberField K]
  [Field Ω] [Algebra K Ω] [Finite J]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

theorem actionSpreadUniform
    (P : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (toricMap : (J → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω))
    (c : schemeTorus K J ⟶ G) (a : I → (G ⟶ B))
    (hi : ∀ z, (toricMap z).toMul = unitPoint K Ω J z ≫ c)
    (hp : ∀ x s, (p x s).toMul = x.toMul ≫ a s)
    (s : 𝓞 K) (hs : s ≠ 0) [Algebra (𝓞 K) R] [IsLocalization.Away s R]

    [Algebra R K] (hu : ∀ x : 𝓞 K, algebraMap R K (algebraMap (𝓞 K) R x) = (x : K))
    {X Y Z : Over (Spec (.of R))} [GrpObj X] [IsCommMonObj X]
    [GrpObj Y] [IsCommMonObj Y] [GrpObj Z] [IsCommMonObj Z] [IsSeparated Y.hom] [IsSeparated X.hom]
    (π : X ⟶ Z) [IsMonHom π] (pr : I → (Z ⟶ Y)) [∀ s, IsMonHom (pr s)]
    (fan : IsLimit (Fan.mk (f := fun _ : I => Y) Z pr))

    (sections : ∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧
       ∃ v : U.toScheme ⟶ X.left, v ≫ π.left = U.ι)
    (incl : schemeTorus R J ⟶ X) (t : schemeTorus R J ⟶ Over.mk (𝟙 (Spec (.of R))))
    (sq : IsPullback incl t π 1)
    [LocallyOfFiniteType X.hom]
    (finite : ∀ N : ℕ, N ≠ 0 → IsFinite (modelMultiply Y N).left)
    (etale : ∀ N : ℕ, N ≠ 0 →
      Etale (modelMultiply ((Over.pullback (invertMultiply R N)).obj Y) N).left)
    (e₀ : G ≅ (Over.pullback (goodOpenSpec R K)).obj X) [IsMonHom e₀.hom]
    (d₀ : B ≅ (Over.pullback (goodOpenSpec R K)).obj Y) [IsMonHom d₀.hom]
    (hproj : ∀ j, a j ≫ d₀.hom = e₀.hom ≫ (Over.pullback (goodOpenSpec R K)).map (π ≫ pr j))
    (htor : c ≫ e₀.hom = torusLift R K J ≫ (Over.pullback (goodOpenSpec R K)).map incl) :
    ∃ T : Finset ℕ, ∀ N, HasModelsOutside G B N P toricMap p T := by

  obtain ⟨hm,hf⟩ := goodLineBase (R:=R) s
  let g := e₀.hom.left ≫ pullback.fst X.hom (goodOpenSpec R K)
  have hg : g ≫ X.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) R)) =
      G.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) := by
    unfold g
    rw [Category.assoc,← Category.assoc (pullback.fst _ _),pullback.condition,
      Category.assoc,← Category.assoc e₀.hom.left]
    have hw : e₀.hom.left ≫ pullback.snd X.hom (goodOpenSpec R K) = G.hom := Over.w _
    rw [hw,goodOpenSpec,← Spec.map_comp]
    exact congrArg (fun z => G.hom ≫ Spec.map z) (CommRingCat.hom_ext (RingHom.ext hu))
  have compare := goodOpenFixed (Ω:=Ω) s hu π pr incl c a e₀ d₀ hproj htor
  obtain ⟨S, _, spread⟩ := goodOpenIntegral (Ω := Ω)
    (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) R))) G P X g hg
  obtain ⟨T, _, units⟩ := good_open_units s hs
  refine ⟨S ∪ T, ?_⟩
  intro N l hl hst hn v hv hvl H O _ _ _ _ _ _ _ _ base compat hm
  obtain ⟨hS, hT⟩ := not_or.mp (mt Finset.mem_union.mpr hst)
  let b : R →+* O := IsLocalization.Away.lift s (units l hl hT base)
  have hbase (x : 𝓞 K) : b (algebraMap (𝓞 K) R x) = base x :=
    IsLocalization.Away.lift_eq _ _ x
  have hb : Spec.map (CommRingCat.ofHom b) ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) R)) =
      Spec.map (CommRingCat.ofHom base) := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hbase))
  have hN : IsUnit (N : O) := by
    by_contra hnu
    have hz := (residue_eq_zero_iff (R := O) (x := (N : O))).mpr hnu
    rw [map_natCast, CharP.cast_eq_zero_iff (ResidueField O) l] at hz
    exact hn hz
  have h0 : N ≠ 0 := fun h => hn (by rw [h]; exact dvd_zero _)
  have := finite N h0
  have := etale N h0
  obtain ⟨e,d,he,hd,proj,square,ct⟩ := compare H O b (fun x => by rw [hbase, compat])
  obtain ⟨r,hr⟩ := spread l hl hS H base compat _ hb e proj
  exact LocalPresentation.from_good_sections_compare G B N P toricMap p H b hN π pr fan
    sections incl t sq c a hi hp e d square ct r hr

#print axioms actionSpreadUniform
end Q484.Height
