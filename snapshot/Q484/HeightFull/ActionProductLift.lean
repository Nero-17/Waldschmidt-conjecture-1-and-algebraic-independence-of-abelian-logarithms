import Q484.Height.SchemeFibre
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {K I : Type} [Field K] [LinearOrder I] [Fintype I]
    {B G : Over (Spec (.of K))} {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (u : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback u v (fibreBaseArrow I B) (fibreTupleArrow f))
local notation "bπ" => (fun i => u ≫ Pi.π (fun _ : I => B) i)
local notation "sπ" => (fun j => v ≫ Pi.π S j)

include sq in
theorem actionProduct_ext {T : Over (Spec (.of K))} {x y : T ⟶ G}
    (ha : ∀ i, x ≫ bπ i = y ≫ bπ i) (hb : ∀ j, x ≫ sπ j = y ≫ sπ j) : x = y := by
  apply sq.hom_ext
  · apply Pi.hom_ext
    intro i
    rw [Category.assoc, Category.assoc]
    exact ha i
  · apply Pi.hom_ext
    intro j
    rw [Category.assoc, Category.assoc]
    exact hb j

include sq in
theorem actionProduct_comp (j : PairIndex I) : sπ j ≫ f j = bπ j.val.1 := by
  simpa only [fibreBaseArrow,fibreTupleArrow,Category.assoc,Pi.lift_comp_π] using
    congrArg (fun a => a ≫ Pi.π (fun _ : PairIndex I => B) j) sq.w.symm

include sq in
theorem actionProduct_lift {T : Over (Spec (.of K))}
    (a : I → (T ⟶ B)) (y : ∀ j, T ⟶ S j) (h : ∀ j, y j ≫ f j = a j.val.1) :
    ∃ r : T ⟶ G, (∀ i, r ≫ bπ i = a i) ∧ ∀ j, r ≫ sπ j = y j := by
  let x := Pi.lift (f := fun _ : I => B) a
  let z := Pi.lift (f := S) y
  have hw : x ≫ fibreBaseArrow I B = z ≫ fibreTupleArrow f := by
    apply Pi.hom_ext
    intro j
    simp only [x,z,fibreBaseArrow,fibreTupleArrow,Category.assoc,Pi.lift_comp_π,
      Pi.lift_comp_π_assoc,h]
  refine ⟨sq.lift x z hw,fun i => ?_, fun j => ?_⟩
  · rw [← Category.assoc,sq.lift_fst]
    exact Pi.lift_comp_π _ _
  · rw [← Category.assoc,sq.lift_snd]
    exact Pi.lift_comp_π _ _

include sq in
theorem actionProduct_mark [GrpObj G] [IsCommMonObj G]
    (a : I → (Over.mk (𝟙 (Spec (.of K))) ⟶ B))
    (y : ∀ j, Over.mk (𝟙 (Spec (.of K))) ⟶ S j) (h : ∀ j, y j ≫ f j = a j.val.1) :
    ∃ R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))),
      (∀ i, R.toMul ≫ bπ i = a i) ∧ ∀ j, R.toMul ≫ sπ j = y j := by
  obtain ⟨r,ha,hy⟩ := actionProduct_lift f u v sq a y h
  exact ⟨Additive.ofMul r,ha,hy⟩

#print axioms actionProduct_mark
end Q484.Height
