import Q484.HeightFull.GoodOpenOutside
import Q484.HeightFull.TorusGalois
import Q484.HeightFull.LineKernel
import Q484.HeightFull.LineModel
import Q484.Height.GeometricPoincare
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division IntegralTorus Filter
variable {I K L A : Type} [LinearOrder I] [Fintype I] [Field K] [NumberField K]
  [Field L] [Algebra K L] [AddCommGroup A]
  {G B : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
  {S : PairIndex I → Over (Spec (.of K))}
  (f : ∀ j, S j ⟶ B)
  (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
  (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
  [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
  [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => B) k)]
  [∀ j, IsMonHom (v ≫ Pi.π S j)]
  (identify : fieldRows B L ≃+ A)
  (incMap : ∀ j, Additive Lˣ →+ fieldRows (S j) L)
  (hex : ∀ j y, identify (mapFieldPoints (L := L) (f j) y) = 0 ↔ ∃ z, incMap j z = y)
  (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
open IsLocalRing
set_option maxHeartbeats 6000000 in
include sq hex in
theorem poincare_models_good_open {A₀ : Type} [CommRing A₀]
    [GrpObj (∏ᶜ fun _ : I => B)] [∀ s, IsMonHom (Pi.π (fun _ : I => B) s)]
    (c : schemeTorus K (PairIndex I) ⟶ G)
    (kernel : c ≫ arrow = lineBase _ ≫ 1)
    (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    (hc : ∀ j, c ≫ v ≫ Pi.π S j = torusProjection K (PairIndex I) j ≫ incl j)
    (hi : ∀ j z, (incMap j z).toMul = unitPoint K L Unit (fun _ => z) ≫ incl j)
    (s : 𝓞 K) (hs : s ≠ 0) [Algebra (𝓞 K) A₀] [IsLocalization.Away s A₀]
    [Mono (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) A₀)))]
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) A₀)))]
    {X Y Z : Over (Spec (.of A₀))} [GrpObj X] [IsCommMonObj X]
    [GrpObj Y] [IsCommMonObj Y] [GrpObj Z] [IsCommMonObj Z] [IsSeparated Y.hom] [IsSeparated X.hom]
    (π : X ⟶ Z) [IsMonHom π] (pr : I → (Z ⟶ Y)) [∀ s, IsMonHom (pr s)]
    (fan : IsLimit (Fan.mk (f := fun _ : I => Y) Z pr))
    (E M : (PairIndex I) → Over Z.left) (zero : ∀ j, Z.left ⟶ (E j).left)
    (hz : ∀ j, zero j ≫ (E j).hom = 𝟙 Z.left)
    (i : ∀ j, M j ⟶ E j) [∀ j, IsOpenImmersion (i j).left]
    (complement : ∀ j, Set.range (i j).left = (Set.range (zero j))ᶜ)
    (lp : ∀ j, Over.mk π.left ⟶ M j)
    (lf : IsLimit (Fan.mk (f := M) (Over.mk π.left) lp))
    (charts : ∀ j, ∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧ LineChart (E j) (zero j) U)
    (incR : schemeTorus A₀ (PairIndex I) ⟶ X) (t : schemeTorus A₀ (PairIndex I) ⟶ Over.mk (𝟙 (Spec (.of A₀))))
    (kerSq : IsPullback incR t π 1)
    [LocallyOfFiniteType X.hom]
    (g : G.left ⟶ X.left)
    (hg : g ≫ X.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) A₀)) =
      G.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))
    (finite : ∀ N : ℕ, N ≠ 0 → IsFinite (modelMultiply Y N).left)
    (etale : ∀ N : ℕ, N ≠ 0 →
      Etale (modelMultiply ((Over.pullback (invertMultiply A₀ N)).obj Y) N).left)
    (compare : ∀ (H : IntermediateField K L) (O : Type) [CommRing O] [IsDomain O]
      [Algebra O H] [IsFractionRing O H] (b : A₀ →+* O),
      (∀ x : 𝓞 K, algebraMap O H (b (algebraMap (𝓞 K) A₀ x)) = algebraMap K H x) →
      let f := Spec.map (CommRingCat.ofHom b)
      let F := Over.pullback f
      letI := b.toAlgebra
      let tH := Spec.map (CommRingCat.ofHom (algebraMap O H))
      let inc := torusLift A₀ O (PairIndex I) ≫ F.map incR
      ∃ (e : (Over.pullback (fieldSpecMap K H)).obj G ≅ (Over.pullback tH).obj (F.obj X))
        (d : (Over.pullback (fieldSpecMap K H)).obj B ≅ (Over.pullback tH).obj (F.obj Y)),
        IsMonHom e.hom ∧ IsMonHom d.hom ∧
        e.hom.left ≫ pullback.fst (F.obj X).hom tH ≫ pullback.fst X.hom f =
          pullback.fst G.hom (fieldSpecMap K H) ≫ g ∧
        (∀ j : I, (Over.pullback (fieldSpecMap K H)).map (arrow ≫ Pi.π (fun _ : I => B) j) ≫ d.hom =
          e.hom ≫ (Over.pullback tH).map (F.map π ≫ F.map (pr j))) ∧
        torusLift K H (PairIndex I) ≫ (Over.pullback (fieldSpecMap K H)).map c ≫ e.hom =
          torusLift O H (PairIndex I) ≫ (Over.pullback tH).map inc) :
    let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
    let φ := (schemeFibreEquiv (L := L) f arrow v sq).trans
      (fibreChange identify (fun j => mapFieldPoints (L := L) (f j)))
    let i' := realizedInjection π incMap hex φ
    let p₀ := realizedProjection π φ
    ∃ T' : Finset ℕ, ∀ p' : fieldRows G L →+ (I → fieldRows B L),
      (∀ y j, identify (p' y j) = p₀ y j) →
      ∀ᶠ N in atTop, HasModelsOutside G B N R i' p' T' := by
  intro π₀ φ i' p₀
  have ht (z : PairIndex I → Additive Lˣ) : (i' z).toMul = unitPoint K L _ z ≫ c := by
    change i' z = Additive.ofMul (unitPoint K L _ z ≫ c)
    apply φ.injective
    change φ (φ.symm (fibreInjection π₀ incMap hex z)) = φ _
    rw [φ.apply_symm_apply]
    apply Subtype.ext
    apply Prod.ext
    · funext s
      change 0 = identify (Additive.ofMul ((unitPoint K L _ z ≫ c) ≫ arrow ≫ Pi.π (fun _ : I => B) s))
      rw [← Category.assoc,Category.assoc (unitPoint K L _ z) c,kernel,
        Category.assoc,Category.assoc,MonObj.one_comp,MonObj.comp_one,MonObj.comp_one]
      exact (map_zero identify).symm
    · funext j
      apply Additive.toMul.injective
      change (incMap j (z j)).toMul = (unitPoint K L _ z ≫ c) ≫ v ≫ Pi.π S j
      rw [hi,Category.assoc,hc,← Category.assoc,unitPoint_projection]
  let p : fieldRows G L →+ (I → fieldRows B L) := AddMonoidHom.pi fun s =>
    mapFieldPoints (arrow ≫ Pi.π (fun _ : I => B) s)
  obtain ⟨T',hm⟩ := models_outside_good_open G B R i' p c
    (fun j => arrow ≫ Pi.π (fun _ : I => B) j) ht (fun _ _ => rfl)
    s hs π pr fan E M zero hz i complement lp lf charts incR t kerSq g hg finite etale compare
  refine ⟨T',?_⟩
  intro p' h
  have he : p' = p := AddMonoidHom.ext fun y => funext fun s => identify.injective (h y s)
  rw [he]
  exact Eventually.of_forall hm

end Q484.Height

