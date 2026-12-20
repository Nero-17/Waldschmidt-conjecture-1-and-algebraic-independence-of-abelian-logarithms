import Q484.HeightFull.RankStopRoot
import Q484.Height.SchemeFibre
import Q484.Height.FibreChange
namespace Q484.HeightFull
open Q484.Height Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 900000

theorem rankStopMilneKernel {K L I A : Type} [Field K] [Field L] [Algebra K L]
    [LinearOrder I] [Fintype I] [AddCommGroup A]
    {G B : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ A)
    (incMap : ∀ j, Additive Lˣ →+ schemePoints (S j) (Over.mk (fieldSpecMap K L)))
    (hex : ∀ j y, identify (mapFieldPoints (L := L) (f j) y) = 0 ↔ ∃ z, incMap j z = y) :
    let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
    let φ := (schemeFibreEquiv (L := L) f arrow v sq).trans
      (fibreChange identify (fun j => mapFieldPoints (L := L) (f j)))
    let i := realizedInjection π incMap hex φ
    let p := realizedProjection π φ
    (∀ a j, identify (mapFieldPoints (arrow ≫ Pi.π (fun _ : I => B) j) (i a)) = 0) ∧
    (∀ j a, mapFieldPoints (v ≫ Pi.π S j) (i a) = incMap j (a j)) ∧
    p = AddMonoidHom.pi (fun j => identify.toAddMonoidHom.comp
      (mapFieldPoints (L:=L) (arrow ≫ Pi.π (fun _ : I => B) j))) := by
  intro π φ i p
  refine ⟨?_,?_,?_⟩
  · intro a j
    change fibreProjection π (φ (φ.symm (fibreInjection π incMap hex a))) j = 0
    rw [φ.apply_symm_apply]
    rfl
  · intro j a
    change fibreComponent π j (φ (φ.symm (fibreInjection π incMap hex a))) = _
    rw [φ.apply_symm_apply]
    rfl
  · ext y j
    rfl

#print axioms rankStopMilneKernel
end Q484.HeightFull

