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
def ActionRankOutside (incl : ∀ j, schemeTorus K Unit ⟶ S j) : Prop :=
  ∀ (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
  (incMap : ∀ j, Additive Lˣ →+ fieldRows (S j) L)
  (hex : ∀ j y, identify (mapFieldPoints (L := L) (f j) y) = 0 ↔ ∃ z, incMap j z = y)
    (hi : ∀ j z, (incMap j z).toMul = unitPoint K L Unit (fun _ => z) ≫ incl j),
    let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
    let φ := (schemeFibreEquiv (L := L) f arrow v sq).trans
      (fibreChange identify (fun j => mapFieldPoints (L := L) (f j)))
    let i' := realizedInjection π incMap hex φ
    let p₀ := realizedProjection π φ
    ∃ T' : Finset ℕ, ∀ p' : fieldRows G L →+ (I → fieldRows B L),
      (∀ y j, identify (p' y j) = p₀ y j) →
      ∀ N, HasModelsOutside G B N R i' p' T'
end Q484.Height
