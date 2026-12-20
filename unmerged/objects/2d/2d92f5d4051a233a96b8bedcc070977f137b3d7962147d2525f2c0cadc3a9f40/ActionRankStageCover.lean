import Q484.HeightFull.ActionRankOpenCover
import Q484.HeightFull.ActionRankLiftCover
import Q484.HeightFull.ActionRankProperPower
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem actionRankStageCover {R K I : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Finite I]
    (Y : Over (Spec (.of R))) [IsProper Y.hom]
    {Z : Over (Spec (.of K))}
    (d : Z ≅ (Over.pullback (goodOpenSpec R K)).obj (∏ᶜ fun _ : I => Y))
    {n : ℕ} (U : Fin n → Z.left.Opens)
    (cover : Surjective (Sigma.desc (fun i => (U i).ι))) :
    ∃ V : Fin n → (∏ᶜ fun _ : I => Y).left.Opens,
      (∀ i, (pullback.fst (∏ᶜ fun _ : I => Y).hom (goodOpenSpec R K)) ⁻¹ᵁ V i =
        d.inv.left ⁻¹ᵁ U i) ∧
      ∃ s : R, s ≠ 0 ∧ ∀ y : (∏ᶜ fun _ : I => Y).left,
        s ∉ ((∏ᶜ fun _ : I => Y).hom y).asIdeal → ∃ i, y ∈ V i := by
  haveI := actionRankProperPower Y I
  apply actionRankLiftCover K (∏ᶜ fun _ : I => Y) (fun i => d.inv.left ⁻¹ᵁ U i)
  intro y
  obtain ⟨i,x,hx⟩ := (actionRankSigmaCover _).mp cover (d.inv.left y)
  exact ⟨i,show d.inv.left y ∈ U i from hx ▸ x.property⟩

#print axioms actionRankStageCover
end Q484.HeightFull
