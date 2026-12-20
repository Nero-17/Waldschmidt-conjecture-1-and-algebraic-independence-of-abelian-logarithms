import Q484.HeightFull.GoodOpenCoherence
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem actionRankFlatInjective {R : Type} [CommRing R] [IsDomain R]
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    (X Y : Over (Spec (.of R))) [Flat X.hom] [IsSeparated Y.hom] :
    Function.Injective (fun f : X ⟶ Y => (Over.pullback (goodOpenSpec R K)).map f) := by
  intro f g h
  haveI : IsDominant (goodOpenSpec R K) := by
    rw [isDominant_iff]
    change DenseRange (PrimeSpectrum.comap (algebraMap R K))
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R K)]
    exact bot_le
  haveI : IsSchemeTheoreticallyDominant (goodOpenSpec R K) :=
    IsSchemeTheoreticallyDominant.of_isDominant _
  haveI : IsSchemeTheoreticallyDominant (pullback.fst X.hom (goodOpenSpec R K)) :=
    IsSchemeTheoreticallyDominant.of_isPullback (IsPullback.of_hasPullback X.hom (goodOpenSpec R K)).flip
  let i : Over.mk (pullback.fst X.hom (goodOpenSpec R K) ≫ X.hom) ⟶ X :=
    Over.homMk (pullback.fst X.hom (goodOpenSpec R K))
  have e : i ≫ f = i ≫ g := by
    ext1
    have h' := congrArg (fun u => u.left ≫ pullback.fst Y.hom (goodOpenSpec R K)) h
    simp only [Over.pullback_map_left, pullback.lift_fst] at h'
    exact h'
  haveI : IsIso (equalizer.ι f g).left := by
    apply IsClosedImmersion.isIso_iff_ker_eq_bot.mpr
    apply le_bot_iff.mp
    refine ((equalizer.lift i e).left.le_ker_comp (equalizer.ι f g).left).trans ?_
    rw [← Over.comp_left, equalizer.lift_ι]
    exact (Scheme.Hom.ker_eq_bot (pullback.fst X.hom (goodOpenSpec R K))).le
  ext1
  rw [← cancel_epi (equalizer.ι f g).left, ← Over.comp_left, ← Over.comp_left, equalizer.condition]
end Q484.HeightFull
