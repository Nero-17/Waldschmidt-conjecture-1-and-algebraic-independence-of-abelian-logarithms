import Q484.HeightFull.DescendTailSystem
import Q484.HeightFull.ActionRankFlatInjective
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem descendStageEqual {K : Type} [Field K] [NumberField K] (j : actionRankIndex K)
    {P X Y S : Scheme.{0}} {p : P ⟶ X} {r : P ⟶ Spec (.of K)}
    {x : X ⟶ Spec (.of (actionRankRing j))} [Flat x]
    (hp : IsPullback p r x (descendTailBase j))
    (u : Y ⟶ S) [IsSeparated u] (a b : X ⟶ Y)
    (hw : a ≫ u = b ≫ u) (he : p ≫ a = p ≫ b) : a = b := by
  letI : Algebra (actionRankRing j) K := (actionRankIn j).toAlgebra
  obtain ⟨_,hd,_⟩ := actionRankBaseRing (actionRankDen j) (actionRankDen_ne j)
    (actionRankRing j) (actionRankIn_base j)
  haveI : IsDominant (descendTailBase j) := by
    rw [isDominant_iff]
    change DenseRange (PrimeSpectrum.comap (actionRankIn j))
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (actionRankIn_injective j)]
    exact bot_le
  haveI : IsSchemeTheoreticallyDominant (descendTailBase j) :=
    IsSchemeTheoreticallyDominant.of_isDominant _
  haveI : IsSchemeTheoreticallyDominant p :=
    IsSchemeTheoreticallyDominant.of_isPullback hp.flip
  let A := Over.mk (a ≫ u)
  let B := Over.mk u
  let f : A ⟶ B := Over.homMk a rfl
  let g : A ⟶ B := Over.homMk b hw.symm
  let i : Over.mk (p ≫ A.hom) ⟶ A := Over.homMk p rfl
  have e : i ≫ f = i ≫ g := Over.OverMorphism.ext he
  haveI : IsSeparated B.hom := inferInstanceAs (IsSeparated u)
  haveI : IsIso (equalizer.ι f g).left := by
    apply IsClosedImmersion.isIso_iff_ker_eq_bot.mpr
    apply le_bot_iff.mp
    refine ((equalizer.lift i e).left.le_ker_comp (equalizer.ι f g).left).trans ?_
    rw [← Over.comp_left,equalizer.lift_ι]
    exact (Scheme.Hom.ker_eq_bot p).le
  change f.left = g.left
  rw [← cancel_epi (equalizer.ι f g).left,← Over.comp_left,← Over.comp_left,equalizer.condition]

#print axioms descendStageEqual
end Q484.HeightFull
