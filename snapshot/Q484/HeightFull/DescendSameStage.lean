import Q484.HeightFull.DescendLocalArrows
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Spread
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem descendSameStage {K : Type} [Field K] [NumberField K] (i : actionRankIndex K)
    {J : Type} [Finite J] {X : J → Scheme.{0}}
    [∀ r, CompactSpace (X r)] [∀ r, QuasiSeparatedSpace (X r)]
    (x : ∀ r, X r ⟶ Spec (.of (actionRankRing i)))
    [∀ r, LocallyOfFinitePresentation (x r)]
    (a : ∀ r, pullback (descendTailBase i) (x r) ⟶ pullback (descendTailBase i) (x r))
    (ha : ∀ r, a r ≫ pullback.fst _ (x r) = pullback.fst _ (x r))
    (lo : actionRankIndex K) :
    ∃ (j : actionRankIndex K) (h : i ≤ j), lo ≤ j ∧
      ∀ r, let t := Spec.map (CommRingCat.ofHom (actionRankTransition h))
           ∃ (p : pullback (descendTailBase i) (x r) ⟶ pullback t (x r))
             (d : pullback t (x r) ⟶ pullback t (x r)),
             IsPullback p (pullback.fst _ (x r)) (pullback.fst t (x r)) (descendTailBase j) ∧
             p ≫ pullback.snd t (x r) = pullback.snd _ (x r) ∧
             d ≫ pullback.fst t (x r) = pullback.fst t (x r) ∧
             p ≫ d = a r ≫ p := by
  obtain ⟨j,h,hlo,hg⟩ := descendLocalArrows i x x a ha lo
  refine ⟨j,h,hlo,?_⟩
  intro r t
  obtain ⟨g,hw,he⟩ := hg r
  have ht : descendTailBase j ≫ t = descendTailBase i := by
    unfold descendTailBase t
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext z
    exact actionRankIn_transition_apply h z
  let p := baseProjection (descendTailBase j) (x r) ht
  have hp : p ≫ pullback.fst t (x r) = pullback.fst _ (x r) ≫ descendTailBase j := by
    simp only [p,baseProjection,pullback.lift_fst]
  have hs : p ≫ pullback.snd t (x r) = pullback.snd _ (x r) := by
    simp only [p,baseProjection,pullback.lift_snd]
  have hc : pullback.fst t (x r) ≫ t = g ≫ x r := by rw [hw,pullback.condition]
  let d := pullback.lift (pullback.fst t (x r)) g hc
  refine ⟨p,d,?_,hs,pullback.lift_fst _ _ hc,?_⟩
  · apply IsPullback.of_right _ hp (IsPullback.of_hasPullback t (x r)).flip
    rw [hs,ht]
    exact (IsPullback.of_hasPullback (descendTailBase i) (x r)).flip
  · apply pullback.hom_ext
    · rw [Category.assoc,Category.assoc,show d ≫ pullback.fst t (x r) =
        pullback.fst t (x r) from pullback.lift_fst _ _ hc,hp,← Category.assoc,ha]
    · rw [Category.assoc,Category.assoc,hs,show d ≫ pullback.snd t (x r) = g from
        pullback.lift_snd _ _ hc]
      exact he

#print axioms descendSameStage
end Q484.HeightFull
