import Q484.HeightComplex.SchemeJointSurj
import Q484.HeightComplex.MarkedSelfEquiv
import Q484.HeightFull.MarkedUnitOrbitNatural
import Q484.Geometry.Universal
import Q484.Geometry.MonHom
namespace Q484.Height
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.HeightFull ComplexFactor
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 1800000
set_option quotPrecheck false
variable {L I : Type} [Field L] [LinearOrder I] [Fintype I]
    {A : AbelianVariety L} (E : VectorExtension A)
    {G : Over (Spec (.of L))} [GrpObj G] [IsCommMonObj G]
    {torus : PairIndex I → Over (Spec (.of L))} [∀ j, GrpObj (torus j)] [∀ j, IsCommMonObj (torus j)]
    (torBase : ∀ j, torus j ⟶ A.variety) [∀ j, IsMonHom (torBase j)]
    {G₀ : Over (Spec (.of L))} [GrpObj G₀] [IsCommMonObj G₀]
    (u₀ : G₀ ⟶ (∏ᶜ fun _ : I => A.variety)) (v₀ : G₀ ⟶ (∏ᶜ torus))
    (sq : IsPullback u₀ v₀ (fibreBaseArrow I A.variety) (fibreTupleArrow torBase))
    [∀ j, IsMonHom (u₀ ≫ Pi.π (fun _ : I => A.variety) j)] [∀ j, IsMonHom (v₀ ≫ Pi.π torus j)]
    (r₀ : G ⟶ G₀) (vE : G ⟶ ∏ᶜ fun _ : I => E.total)
    (joint : IsPullback r₀ vE u₀ (Pi.lift fun i => Pi.π (fun _ : I => E.total) i ≫ E.projection))
    [IsMonHom r₀] [∀ i, IsMonHom (vE ≫ Pi.π (fun _ : I => E.total) i)]
local notation "labelPair" => (fun (i : I) (j : upperMarks i) => (⟨(i,j.val),j.property⟩ : PairIndex I))
local instance jointProjectionMon : IsMonHom E.projection :=
  isMonHom_of_additive E.projection E.additive

private theorem selfGroundMap {B T : Over (Spec (.of L))} [GrpObj B] [IsCommMonObj B]
    [GrpObj T] [IsCommMonObj T] (f : T ⟶ B) [IsMonHom f] (x : schemePoints T (fieldSource L)) :
    markedSelfEquiv B (markedGroundMap f x) = mapFieldPoints f (markedSelfEquiv T x) :=
  markedOrbitNatural L f x

include sq joint in
theorem rankArchJointBase (a : I → A.points) (R : I → E.points)
    (b : ∀ i j, schemePoints (torus (labelPair i j)) (fieldSource L))
    (hR : ∀ i, E.project _ (R i) = a i)
    (hT : ∀ i j, markedGroundMap (torBase (labelPair i j)) (b i j) = a i) :
    ∃ Rstar : schemePoints G (fieldSource L),
      (∀ i, markedGroundMap (vE ≫ Pi.π (fun _ : I => E.total) i) Rstar = R i) ∧
      (∀ i j, markedGroundMap (r₀ ≫ v₀ ≫ Pi.π torus (labelPair i j)) Rstar = b i j) := by
  have hv (i) : markedGroundMap E.projection (R i) = a i := hR i
  obtain ⟨x,_,ht,hr⟩ := schemeJointSurj (L:=L) torBase u₀ v₀ sq E.projection r₀ vE joint
    (fun i => markedSelfEquiv _ (a i)) (fun i j => markedSelfEquiv _ (b i j))
    (fun i => markedSelfEquiv _ (R i))
    (fun i j => by rw [← selfGroundMap,hT]) (fun i => by rw [← selfGroundMap,hv])
  refine ⟨(markedSelfEquiv G).symm x,?_,?_⟩
  · intro i
    apply (markedSelfEquiv E.total).injective
    rw [selfGroundMap,AddEquiv.apply_symm_apply,hr]
  · intro i j
    apply (markedSelfEquiv (torus (labelPair i j))).injective
    rw [selfGroundMap,AddEquiv.apply_symm_apply,ht]
#print axioms rankArchJointBase
end Q484.Height
