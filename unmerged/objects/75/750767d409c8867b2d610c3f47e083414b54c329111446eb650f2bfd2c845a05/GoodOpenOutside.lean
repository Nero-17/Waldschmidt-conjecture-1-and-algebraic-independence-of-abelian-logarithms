import Q484.HeightFull.GoodOpenCompare
import Q484.HeightFull.GoodOpenIntegral
import Q484.HeightFull.GoodOpenBase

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

theorem models_outside_good_open
    (P : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (toricMap : (J → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω))
    (c : schemeTorus K J ⟶ G) (a : I → (G ⟶ B))
    (hi : ∀ z, (toricMap z).toMul = unitPoint K Ω J z ≫ c)
    (hp : ∀ x s, (p x s).toMul = x.toMul ≫ a s)
    (s : 𝓞 K) (hs : s ≠ 0) [Algebra (𝓞 K) R] [IsLocalization.Away s R]
    [Mono (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) R)))]
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) R)))]
    {X Y Z : Over (Spec (.of R))} [GrpObj X] [IsCommMonObj X]
    [GrpObj Y] [IsCommMonObj Y] [GrpObj Z] [IsCommMonObj Z] [IsSeparated Y.hom] [IsSeparated X.hom]
    (π : X ⟶ Z) [IsMonHom π] (pr : I → (Z ⟶ Y)) [∀ s, IsMonHom (pr s)]
    (fan : IsLimit (Fan.mk (f := fun _ : I => Y) Z pr))
    (E L : J → Over Z.left) (zero : ∀ j, Z.left ⟶ (E j).left)
    (hz : ∀ j, zero j ≫ (E j).hom = 𝟙 Z.left)
    (i : ∀ j, L j ⟶ E j) [∀ j, IsOpenImmersion (i j).left]
    (complement : ∀ j, Set.range (i j).left = (Set.range (zero j))ᶜ)
    (lp : ∀ j, Over.mk π.left ⟶ L j)
    (lf : IsLimit (Fan.mk (f := L) (Over.mk π.left) lp))
    (charts : ∀ j, ∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧ LineChart (E j) (zero j) U)
    (incl : schemeTorus R J ⟶ X) (t : schemeTorus R J ⟶ Over.mk (𝟙 (Spec (.of R))))
    (sq : IsPullback incl t π 1)
    [LocallyOfFiniteType X.hom]
    (g : G.left ⟶ X.left)
    (hg : g ≫ X.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) R)) =
      G.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))
    (finite : ∀ N : ℕ, N ≠ 0 → IsFinite (modelMultiply Y N).left)
    (etale : ∀ N : ℕ, N ≠ 0 →
      Etale (modelMultiply ((Over.pullback (invertMultiply R N)).obj Y) N).left)
    (compare : ∀ (H : IntermediateField K Ω) (O : Type) [CommRing O] [IsDomain O]
      [Algebra O H] [IsFractionRing O H] (b : R →+* O),
      (∀ x : 𝓞 K, algebraMap O H (b (algebraMap (𝓞 K) R x)) = algebraMap K H x) →
      let f := Spec.map (CommRingCat.ofHom b)
      let F := Over.pullback f
      letI := b.toAlgebra
      let tH := Spec.map (CommRingCat.ofHom (algebraMap O H))
      let inc := torusLift R O J ≫ F.map incl
      ∃ (e : (Over.pullback (fieldSpecMap K H)).obj G ≅ (Over.pullback tH).obj (F.obj X))
        (d : (Over.pullback (fieldSpecMap K H)).obj B ≅ (Over.pullback tH).obj (F.obj Y)),
        IsMonHom e.hom ∧ IsMonHom d.hom ∧
        e.hom.left ≫ pullback.fst (F.obj X).hom tH ≫ pullback.fst X.hom f =
          pullback.fst G.hom (fieldSpecMap K H) ≫ g ∧
        (∀ j, (Over.pullback (fieldSpecMap K H)).map (a j) ≫ d.hom =
          e.hom ≫ (Over.pullback tH).map (F.map π ≫ F.map (pr j))) ∧
        torusLift K H J ≫ (Over.pullback (fieldSpecMap K H)).map c ≫ e.hom =
          torusLift O H J ≫ (Over.pullback tH).map inc) :
    ∃ T : Finset ℕ, ∀ N, HasModelsOutside G B N P toricMap p T := by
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
  exact LocalPresentation.from_good_open_compare G B N P toricMap p H b hN π pr fan
    E L zero hz i complement lp lf charts incl t sq c a hi hp e d square ct r hr

end Q484.Height
