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
  (i : (PairIndex I → Additive Lˣ) →+ fieldRows G L)
  (p : fieldRows G L →+ (I → fieldRows B L))

set_option maxHeartbeats 5000000 in
include sq hex in
theorem realized_models
    (hp : ∀ x s, (p x s).toMul = x.toMul ≫ arrow ≫ Pi.π (fun _ : I => B) s)
    (zero : ∀ z, p (i z) = 0)
    (comp : ∀ j z, (i z).toMul ≫ v ≫ Pi.π S j = (incMap j (z j)).toMul)
    (T : Finset ℕ) (models : ∀ N, HasModelsOutside G B N R i p T) :
    let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
    let φ := (schemeFibreEquiv (L := L) f arrow v sq).trans
      (fibreChange identify (fun j => mapFieldPoints (L := L) (f j)))
    let i' := realizedInjection π incMap hex φ
    let p₀ := realizedProjection π φ
    ∀ p' : fieldRows G L →+ (I → fieldRows B L),
      (∀ y j, identify (p' y j) = p₀ y j) →
      ∀ᶠ N in atTop, HasModelsOutside G B N R i' p' T := by
  intro π φ i' p₀ p' he
  have hproj (y : fieldRows G L) (s : I) : p₀ y s = identify (p y s) :=
    congrArg identify (Additive.toMul.injective (hp y s).symm)
  have hpp : p' = p := AddMonoidHom.ext fun y => funext fun s =>
    identify.injective ((he y s).trans (hproj y s))
  have hii : i' = i := by
    apply AddMonoidHom.ext
    intro z
    apply φ.injective
    change φ (φ.symm (fibreInjection π incMap hex z)) = φ (i z)
    rw [φ.apply_symm_apply]
    apply Subtype.ext
    apply Prod.ext
    · funext s
      change 0 = p₀ (i z) s
      rw [hproj,zero]
      exact (map_zero identify).symm
    · funext j
      exact Additive.toMul.injective (comp j z).symm
  rw [hpp,hii]
  exact Eventually.of_forall models

end Q484.Height
