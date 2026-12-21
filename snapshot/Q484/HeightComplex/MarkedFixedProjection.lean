import Q484.Height.SchemeChange
import Q484.Height.FibreRealization
import Q484.Readout.Tower
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Height Q484.Readout
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 900000

theorem markedFixedProjection {K L I : Type} [Field K] [Field L] [Algebra K L]
    (M : Type) [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]
    [LinearOrder I] [Fintype I]
    {B G : Over (Spec (.of K))} {H : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, H j ⟶ B)
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ H))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
    [GrpObj B] [IsCommMonObj B] [GrpObj G] [IsCommMonObj G]
    [∀ j, GrpObj (H j)] [∀ j, IsCommMonObj (H j)] [∀ j, IsMonHom (f j)]
    [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => B) k)] [∀ j, IsMonHom (v ≫ Pi.π H j)]
    {A : Type} [AddCommGroup A] (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ A)
    (base : schemePoints G (Over.mk (fieldSpecMap K M)) →+ (I → schemePoints B (Over.mk (fieldSpecMap K M))))
    (hb : ∀ z i, base z i = mapFieldPoints (arrow ≫ Pi.π (fun _ : I => B) i) z) :
    let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
    let φ := (schemeFibreEquiv (L := L) f arrow v sq).trans
      (fibreChange identify (fun j => mapFieldPoints (L := L) (f j)))
    let p := realizedProjection π φ
    ∀ z i, p (towerPoints K M L G z) i = identify (towerPoints K M L B (base z i)) := by
  intro π φ p z i
  change identify (mapFieldPoints (arrow ≫ Pi.π (fun _ : I => B) i) (towerPoints K M L G z)) = _
  rw [hb]
  apply congrArg identify
  apply Additive.toMul.injective
  exact Category.assoc (towerArrow K M L) z.toMul (arrow ≫ Pi.π (fun _ : I => B) i)

#print axioms markedFixedProjection
end Q484.HeightFull
