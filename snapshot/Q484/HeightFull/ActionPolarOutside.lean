import Q484.HeightFull.ActionMilneModel
import Q484.HeightFull.GoodLineDiagonal
import Q484.HeightFull.PoincareModels

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open Q484.Height Q484.Geometry Q484.Readout Q484.Division Q484.Height.IntegralTorus Filter
open Q484.Projection.ProjectiveChart IsLocalRing
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

variable {I K L A : Type} [LinearOrder I] [Fintype I] [Field K] [NumberField K]
  [Field L] [Algebra K L] [AddCommGroup A] [Algebra K ℂ]
  {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
  {C : AbelianVariety K} {S : PairIndex I → Over (Spec (.of K))}
local notation "B" => C.variety

/-- The torus is fixed by the selected Milne axes before any integral models are supplied. -/
theorem actionPolarOutside
    (f : ∀ j, S j ⟶ B)
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    [GrpObj (∏ᶜ fun _ : I => B)] [∀ s, IsMonHom (Pi.π (fun _ : I => B) s)]
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    {e : C.variety.left ⟶ space (Fin 3) K} {r : PairIndex I → fieldRows B ℂ}
    (models : ∀ j, ActionMilneModel (C := C) (f j) e (r j))
    (identify : fieldRows B L ≃+ A)
    (incMap : ∀ j, Additive Lˣ →+ fieldRows (S j) L)
    (hi : ∀ j z, (incMap j z).toMul = unitPoint K L Unit (fun _ => z) ≫ (models j).inc)
    (hex : ∀ j y, identify (mapFieldPoints (L := L) (f j) y) = 0 ↔ ∃ z, incMap j z = y)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K))))) :
    ∃ c : schemeTorus K (PairIndex I) ⟶ G, c ≫ arrow = lineBase _ ≫ 1 ∧
      (∀ j, c ≫ v ≫ Pi.π S j = torusProjection K (PairIndex I) j ≫ (models j).inc) ∧
      ∀ (X₀ : Over (Spec (.of (𝓞 K)))) [LocallyOfFiniteType X₀.hom]
        (g : G.left ⟶ X₀.left),
      g ≫ X₀.hom = G.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) →
      ∀ T : Finset ℕ,
      (∀ l : ℕ, l.Prime → l ∉ T → ∀ N : ℕ, ¬ l ∣ N →
        ∀ (H : IntermediateField K L) (O : Type) [CommRing O] [IsDomain O]
          [IsDiscreteValuationRing O] [HenselianLocalRing O]
          [IsAlgClosed (ResidueField O)] [CharP (ResidueField O) l]
          [Algebra O H] [IsFractionRing O H] (base : 𝓞 K →+* O),
          (∀ x : 𝓞 K, algebraMap O H (base x) = algebraMap K H (x : K)) →
          LineModel G B X₀ g (fun s => arrow ≫ Pi.π (fun _ : I => B) s) c N H base) →
      let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
      let φ := (schemeFibreEquiv (L := L) f arrow v sq).trans
        (fibreChange identify (fun j => mapFieldPoints (L := L) (f j)))
      let i' := realizedInjection π incMap hex φ
      let p₀ := realizedProjection π φ
      ∃ T' : Finset ℕ, ∀ p' : fieldRows G L →+ (I → fieldRows B L),
        (∀ y j, identify (p' y j) = p₀ y j) →
        ∀ᶠ N in atTop, HasModelsOutside G B N R i' p' T' := by
  have hk (j : PairIndex I) : IsPullback (models j).inc (lineBase _) (f j) 1 := by
    rw [lineBase_unique (lineBase _) (models j).t]
    exact (models j).sq
  obtain ⟨c,hc,hv⟩ := goodLineTorus f arrow v sq (fun j => (models j).inc) hk
  refine ⟨c,hc,hv,?_⟩
  intro X₀ _ g hg T spread
  exact poincare_models f arrow v sq identify incMap hex R X₀ g hg c hc
    (fun j => (models j).inc) hv hi T spread

#print axioms actionPolarOutside
end Q484.HeightFull
