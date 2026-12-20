import Q484.HeightFull.ActionSpreadProduct
import Q484.HeightFull.GoodLineChart
import Q484.HeightFull.ActionSpreadKernel
import Q484.HeightFull.ActionSpreadSections
import Q484.SingleCrystal.WindowLineSections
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


open Q484.JointCrystal
theorem actionSpreadGeneric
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

    :
    let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
    let φ := (schemeFibreEquiv (L := L) f arrow v sq).trans
      (fibreChange identify (fun j => mapFieldPoints (L := L) (f j)))
    let i' := realizedInjection π incMap hex φ
    let p₀ := realizedProjection π φ
    ∃ c : schemeTorus K (PairIndex I) ⟶ G, IsPullback c (lineBase _) arrow 1 ∧
      (∀ j, c ≫ v ≫ Pi.π S j = torusProjection K (PairIndex I) j ≫ (models j).inc) ∧
      (∀ z, (i' z).toMul = unitPoint K L _ z ≫ c) ∧
      (∀ p' : fieldRows G L →+ (I → fieldRows B L), (∀ y j, identify (p' y j) = p₀ y j) →
        ∀ x j, (p' x j).toMul = x.toMul ≫ arrow ≫ Pi.π (fun _ : I => B) j) ∧
      ∃ (n : ℕ) (U : Fin n → (∏ᶜ (fun _ : I => B)).left.Opens),
        (∀ y, ∃ i, y ∈ U i) ∧
        ∀ i, ∃ s : (U i).toScheme ⟶ G.left, s ≫ arrow.left = (U i).ι := by
  intro π₀ φ i' p₀
  have hk (j : PairIndex I) : IsPullback (models j).inc (lineBase _) (f j) 1 := by
    rw [lineBase_unique (lineBase _) (models j).t]
    exact (models j).sq
  obtain ⟨c,kernel,hc⟩ := goodLineTorus f arrow v sq (fun j => (models j).inc) hk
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

  refine ⟨c,actionSpreadKernel f arrow v sq _ hk c kernel hc,hc,ht,?_,?_⟩
  · intro p' hp x j
    exact congrArg Additive.toMul (identify.injective (hp x j) :
      p' x j = mapFieldPoints (L:=L) (arrow ≫ Pi.π (fun _ : I => B) j) x)
  · have hcomp : QuasiCompact (∏ᶜ fun _ : I => B).hom :=
      goodLineFanProperty (@QuasiCompact.{0}) (fun _ => by intros; infer_instance)
        (Pi.π (fun _ : I => B)) (limit.isLimit (Discrete.functor (fun _ : I => B)))
        (fun _ => by infer_instance)
    have := QuasiCompact.compactSpace_of_compactSpace (∏ᶜ fun _ : I => B).hom
    exact actionSpreadProductFinite f arrow v sq (fun j => windowMilneSections (models j))
#print axioms actionSpreadGeneric
end Q484.HeightFull
