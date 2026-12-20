import Q484.HeightFull.ActionSpreadSections
import Q484.Height.SchemeFibre

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.Obj
namespace Q484.Height
open Q484.JointCrystal Q484.HeightFull Q484.Geometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {K I : Type} [Field K] [LinearOrder I] [Fintype I]
    {G B : Over (Spec (.of K))} {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))

theorem actionSpreadTuple (hs : ∀ j, curveHasSections (f j)) :
    curveHasSections (fibreTupleArrow f) := by
  let X := ∏ᶜ fun _ : PairIndex I => B
  intro x
  choose U hu s he using fun j => curve_local_section_pullback (f j) (hs j)
    (Pi.π (fun _ : PairIndex I => B) j) x
  let V : X.left.Opens := ⟨⋂ j, (U j : Set X.left), isOpen_iInter_of_finite fun j => (U j).isOpen⟩
  have h (j : PairIndex I) : V ≤ U j := Set.iInter_subset (fun k => (U k : Set X.left)) j
  have hw (j : PairIndex I) :
      X.left.homOfLE (h j) ≫ (openSource X (U j)).hom = (openSource X V).hom := by
    change _ ≫ (U j).ι ≫ X.hom = V.ι ≫ X.hom
    rw [← Category.assoc, Scheme.homOfLE_ι]
  let t (j : PairIndex I) : openSource X V ⟶ openSource X (U j) :=
    Over.homMk (X.left.homOfLE (h j)) (hw j)
  have ht (j : PairIndex I) : t j ≫ openArrow X (U j) = openArrow X V :=
    Over.OverMorphism.ext (Scheme.homOfLE_ι X.left (h j))
  refine ⟨V,Set.mem_iInter.mpr hu,Pi.lift (fun j => t j ≫ s j),?_⟩
  apply Pi.hom_ext
  intro j
  simp only [fibreTupleArrow,Category.assoc,Pi.lift_comp_π,Pi.lift_comp_π_assoc,he]
  rw [← Category.assoc,ht]

include sq in
theorem actionSpreadProduct (hs : ∀ j, curveHasSections (f j)) :
    curveHasSections arrow :=
  (actionSpreadTuple f hs).pullback sq.flip

include sq in
theorem actionSpreadProductFinite [CompactSpace (∏ᶜ fun _ : I => B).left]
    (hs : ∀ j, curveHasSections (f j)) :
    ∃ (n : ℕ) (U : Fin n → (∏ᶜ fun _ : I => B).left.Opens),
      (∀ y : (∏ᶜ fun _ : I => B).left, ∃ i, y ∈ U i) ∧
      ∀ i, ∃ s : (U i).toScheme ⟶ G.left, s ≫ arrow.left = (U i).ι :=
  actionSpreadSectionsFinite arrow (actionSpreadProduct f arrow v sq hs)

#print axioms actionSpreadTuple
#print axioms actionSpreadProduct
#print axioms actionSpreadProductFinite
end Q484.Height
