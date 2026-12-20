import Q484.HeightFull.ActionRankLimitSpread
import Q484.HeightFull.ActionRankLocalizeBase

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Q484.Height
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem descendCoverTail {K R I : Type} [Field K] [NumberField K] [CommRing R]
    [Algebra (𝓞 K) R] [Algebra R K] [Finite I]
    (a : 𝓞 K) (ha : a ≠ 0) [IsLocalization.Away a R]
    (hu : ∀ x : 𝓞 K, algebraMap R K (algebraMap (𝓞 K) R x) = (x : K))
    (Y : Over (Spec (.of R))) [IsProper Y.hom]
    {Z : Over (Spec (.of K))}
    (d : Z ≅ (Over.pullback (goodOpenSpec R K)).obj (∏ᶜ fun _ : I => Y))
    {n : ℕ} (U : Fin n → Z.left.Opens)
    (cover : Surjective (Sigma.desc (fun i => (U i).ι))) :
    ∃ (V : Fin n → (∏ᶜ fun _ : I => Y).left.Opens),
      (∀ i, (pullback.fst (∏ᶜ fun _ : I => Y).hom (goodOpenSpec R K)) ⁻¹ᵁ V i =
        d.inv.left ⁻¹ᵁ U i) ∧
      ∃ (i : actionRankIndex K) (f : R →+* actionRankRing i),
        (actionRankIn i).comp f = algebraMap R K ∧
        ∀ (j : actionRankIndex K) (h : i ≤ j) (X : Over (Spec (.of (actionRankRing j))))
          (b : X.left ⟶ (∏ᶜ fun _ : I => Y).left),
          b ≫ (∏ᶜ fun _ : I => Y).hom =
            X.hom ≫ Spec.map (CommRingCat.ofHom ((actionRankTransition h).comp f)) →
          Surjective (Sigma.desc (fun r => (b ⁻¹ᵁ V r).ι)) := by
  obtain ⟨noeth,domain,frac⟩ := actionRankBaseRing a ha R hu
  obtain ⟨V,hV,t,ht,hcover⟩ := actionRankStageCover Y d U cover
  obtain ⟨i,f,hf,_,tail⟩ := actionRankLocalizeTail a ha hu t ht
  refine ⟨V,hV,i,f,hf,?_⟩
  intro j h X b hover
  exact actionRankPullCover _ V t hcover b
    (actionRankPullUnit _ t b X.hom _ (tail j h).2 hover)

#print axioms descendCoverTail
end Q484.HeightFull
