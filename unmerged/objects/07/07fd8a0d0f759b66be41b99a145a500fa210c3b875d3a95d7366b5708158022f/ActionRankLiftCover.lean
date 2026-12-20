import Q484.HeightFull.ActionRankOpenClosure
import Q484.HeightFull.ActionRankFiberPoint
import Q484.HeightFull.ActionRankEmptyImage
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem actionRankLiftCover {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    (Y : Over (Spec (.of R))) [IsProper Y.hom] {I : Type} [Finite I]
    (U : I → (pullback Y.hom (goodOpenSpec R K)).Opens)
    (cover : ∀ y : (pullback Y.hom (goodOpenSpec R K) : Scheme), ∃ i, y ∈ U i) :
    ∃ V : I → Y.left.Opens, (∀ i, (pullback.fst Y.hom (goodOpenSpec R K)) ⁻¹ᵁ V i = U i) ∧
      ∃ s : R, s ≠ 0 ∧ ∀ y : Y.left, s ∉ (Y.hom y).asIdeal → ∃ i, y ∈ V i := by
  choose V hv using fun i => actionRankOpenClosure K Y (U i)
  refine ⟨V,hv,actionRankEmptyImage Y V ?_⟩
  intro y hy
  obtain ⟨x,rfl⟩ := actionRankFiberPoint K Y y hy
  obtain ⟨i,hi⟩ := cover x
  refine ⟨i,?_⟩
  change x ∈ (pullback.fst Y.hom (goodOpenSpec R K)) ⁻¹ᵁ V i
  rw [hv]
  exact hi

#print axioms actionRankLiftCover
end Q484.HeightFull
