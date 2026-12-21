import Q484.SingleCrystal.ChainRootBettiAt
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height Q484.Crystal Q484.Upper Q484.Readout Q484.Mixed Q484.Height.ComplexFactor
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
variable {K F I : Type} [Field K] [Field F] [Algebra K F] [LinearOrder I] [Fintype I]
  {B G : Over (Spec (.of K))} {H : PairIndex I → Over (Spec (.of K))}
  (f : ∀ j, H j ⟶ B)
  (u : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ H))
  (sq : IsPullback u v (fibreBaseArrow I B) (fibreTupleArrow f))
  [GrpObj B] [IsCommMonObj B] [GrpObj G] [IsCommMonObj G]
  [∀ j, GrpObj (H j)] [∀ j, IsCommMonObj (H j)] [∀ j, IsMonHom (f j)]
  [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => B) k)] [∀ j, IsMonHom (v ≫ Pi.π H j)]

include sq in
theorem chainRootFiber :
    let π := fun i => mapFieldPoints (L:=F) (u ≫ Pi.π (fun _ : I => B) i)
    let πT := fun i (j : upperMarks i) => mapFieldPoints (L:=F) (f ⟨(i,j.val),j.property⟩)
    let liftT := fun i (j : upperMarks i) => mapFieldPoints (L:=F) (v ≫ Pi.π H ⟨(i,j.val),j.property⟩)
    (∀ i j z, πT i j (liftT i j z) = π i z) ∧
    (∀ (g : F ≃ₐ[K] F) i j z, liftT i j (g • z) = g • liftT i j z) ∧
    (∀ x, (∀ i, π i x = 0) → (∀ i j, liftT i j x = 0) → x = 0) ∧
    (∀ (a : I → schemePoints B (Over.mk (fieldSpecMap K F)))
      (b : ∀ i (j : upperMarks i), schemePoints (H ⟨(i,j.val),j.property⟩) (Over.mk (fieldSpecMap K F))),
      (∀ i j, πT i j (b i j) = a i) → ∃ x, (∀ i, π i x = a i) ∧ ∀ i j, liftT i j x = b i j) := by
  intro π πT liftT
  let e := schemeFibreEquiv (L:=F) f u v sq
  refine ⟨fun i j z => (e z).property ⟨(i,j.val),j.property⟩,
    fun g i j z => mapFieldPoints_smul (v ≫ Pi.π H ⟨(i,j.val),j.property⟩) g z,?_,?_⟩
  · intro x ha hb
    apply e.injective
    rw [map_zero]
    apply Subtype.ext
    exact Prod.ext (funext ha) (funext fun j => hb j.val.1 ⟨j.val.2,j.property⟩)
  · intro a b h
    let y : fibreGroup (fun j => mapFieldPoints (L:=F) (f j)) :=
      ⟨(a,fun j => b j.val.1 ⟨j.val.2,j.property⟩),fun j => h j.val.1 ⟨j.val.2,j.property⟩⟩
    obtain ⟨x,hx⟩ := e.surjective y
    exact ⟨x,fun i => congrArg (fun t => t.val.1 i) hx,
      fun i j => congrArg (fun t => t.val.2 ⟨(i,j.val),j.property⟩) hx⟩
#print axioms chainRootFiber
end Q484.JointCrystal
