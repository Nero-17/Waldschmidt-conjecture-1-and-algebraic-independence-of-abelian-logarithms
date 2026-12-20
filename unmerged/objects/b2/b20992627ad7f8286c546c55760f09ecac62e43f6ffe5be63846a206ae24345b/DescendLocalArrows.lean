import Q484.HeightFull.DescendTailSystem
import Q484.HeightFull.DescendFiniteArrows
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
namespace Q484.HeightFull
open Q484.Spread
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem descendLocalArrows {K : Type} [Field K] [NumberField K] (i : actionRankIndex K)
    {J : Type} [Finite J] {X Y : J → Scheme.{0}}
    [∀ r, CompactSpace (X r)] [∀ r, QuasiSeparatedSpace (X r)]
    (x : ∀ r, X r ⟶ Spec (.of (actionRankRing i)))
    (y : ∀ r, Y r ⟶ Spec (.of (actionRankRing i)))
    [∀ r, LocallyOfFinitePresentation (y r)]
    (a : ∀ r, pullback (descendTailBase i) (x r) ⟶ pullback (descendTailBase i) (y r))
    (ha : ∀ r, a r ≫ pullback.fst _ (y r) = pullback.fst _ (x r))
    (lo : actionRankIndex K) :
    ∃ (j : actionRankIndex K) (h : i ≤ j), lo ≤ j ∧
      ∀ r, ∃ g : pullback (Spec.map (CommRingCat.ofHom (actionRankTransition h))) (x r) ⟶ Y r,
        g ≫ y r = pullback.snd _ (x r) ≫ x r ∧
        baseProjection (Spec.map (CommRingCat.ofHom (actionRankIn j))) (x r)
          (show Spec.map (CommRingCat.ofHom (actionRankIn j)) ≫
              Spec.map (CommRingCat.ofHom (actionRankTransition h)) = descendTailBase i by
            rw [← Spec.map_comp]
            apply congrArg Spec.map
            ext z
            exact actionRankIn_transition_apply h z) ≫ g =
          a r ≫ pullback.snd _ (y r) := by
  letI := descendTailAffine i
  have he := descendFiniteArrows (descendTailDiagram i) (descendTailStructure i)
    (descendTailCone i) (descendTailLimit i) (descendTailBase i) (descendTailCompatible i)
    x y a ha
  obtain ⟨d,hd,hg⟩ := ((eventually_ge_atTop lo).and he).exists
  exact ⟨i ⊔ d,le_sup_left,hd.trans le_sup_right,hg⟩

#print axioms descendLocalArrows
end Q484.HeightFull

