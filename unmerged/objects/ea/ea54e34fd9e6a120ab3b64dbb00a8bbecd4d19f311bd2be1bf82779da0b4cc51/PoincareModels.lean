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
theorem poincare_models
    [GrpObj (∏ᶜ fun _ : I => B)] [∀ s, IsMonHom (Pi.π (fun _ : I => B) s)]
    (X₀ : Over (Spec (.of (𝓞 K)))) [LocallyOfFiniteType X₀.hom]
    (g : G.left ⟶ X₀.left)
    (hg : g ≫ X₀.hom = G.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))
    (c : schemeTorus K (PairIndex I) ⟶ G)
    (kernel : c ≫ arrow = lineBase _ ≫ 1)
    (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    (hc : ∀ j, c ≫ v ≫ Pi.π S j = torusProjection K (PairIndex I) j ≫ incl j)
    (hi : ∀ j z, (incMap j z).toMul = unitPoint K L Unit (fun _ => z) ≫ incl j)
    (T : Finset ℕ)
    (models : ∀ l : ℕ, l.Prime → l ∉ T → ∀ N : ℕ, ¬ l ∣ N →
      ∀ (H : IntermediateField K L) (O : Type) [CommRing O] [IsDomain O]
        [IsDiscreteValuationRing O] [HenselianLocalRing O]
        [IsAlgClosed (ResidueField O)] [CharP (ResidueField O) l]
        [Algebra O H] [IsFractionRing O H] (base : 𝓞 K →+* O),
        (∀ x : 𝓞 K, algebraMap O H (base x) = algebraMap K H (x : K)) →
        LineModel G B X₀ g (fun s => arrow ≫ Pi.π (fun _ : I => B) s) c N H base) :
    let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
    let φ := (schemeFibreEquiv (L := L) f arrow v sq).trans
      (fibreChange identify (fun j => mapFieldPoints (L := L) (f j)))
    let i' := realizedInjection π incMap hex φ
    let p₀ := realizedProjection π φ
    ∃ T' : Finset ℕ, ∀ p' : fieldRows G L →+ (I → fieldRows B L),
      (∀ y j, identify (p' y j) = p₀ y j) →
      ∀ᶠ N in atTop, HasModelsOutside G B N R i' p' T' := by
  intro π φ i' p₀
  have ht (z : PairIndex I → Additive Lˣ) : (i' z).toMul = unitPoint K L _ z ≫ c := by
    change i' z = Additive.ofMul (unitPoint K L _ z ≫ c)
    apply φ.injective
    change φ (φ.symm (fibreInjection π incMap hex z)) = φ _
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
  obtain ⟨T',hm⟩ := models_outside_of_lines G B X₀ g
    (fun s => arrow ≫ Pi.π (fun _ : I => B) s) c hg R i' p ht (fun _ _ => rfl) T models
  refine ⟨T',?_⟩
  intro p' h
  have he : p' = p := AddMonoidHom.ext fun y => funext fun s => identify.injective (h y s)
  rw [he]
  exact Eventually.of_forall hm

end Q484.Height
