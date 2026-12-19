import Q484.HeightFull.DescendPairFinite
import Q484.HeightFull.DescendInitialStage
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

theorem descendPairStage {K R : Type} [Field K] [NumberField K] [CommRing R]
    [Algebra R K] [IsNoetherianRing R] (i : actionRankIndex K) (f : R →+* actionRankRing i)
    (hf : (actionRankIn i).comp f = algebraMap R K)
    (J : Type) [Finite J] (Z : Over (Spec (.of R))) [IsProper Z.hom]
    {n : ℕ} (V : Fin n → Z.left.Opens) (lo : actionRankIndex K) :
    let u := fun r : Fin n × Fin n => (V r.1 ⊓ V r.2 : Z.left.Opens).ι ≫ Z.hom
    let v := (schemeTorus R J).hom
    let x := fun r => pullback.fst (u r) v ≫ u r
    let b := goodOpenSpec R K
    ∀ a : ∀ r, pullback b (x r) ⟶ pullback b (x r),
      (∀ r, a r ≫ pullback.fst _ (x r) = pullback.fst _ (x r)) →
      ∃ (j : actionRankIndex K) (h : i ≤ j), lo ≤ j ∧
        ∀ r, let t := Spec.map (CommRingCat.ofHom ((actionRankTransition h).comp f))
             ∃ (p : pullback b (x r) ⟶ pullback t (x r))
               (d : pullback t (x r) ⟶ pullback t (x r)),
               IsPullback p (pullback.fst _ (x r)) (pullback.fst t (x r)) (descendTailBase j) ∧
               p ≫ pullback.snd t (x r) = pullback.snd _ (x r) ∧
               d ≫ pullback.fst t (x r) = pullback.fst t (x r) ∧
               p ≫ d = a r ≫ p := by
  intro u v x b a ha
  let X := fun r => pullback (u r) v
  have hfin := fun r : Fin n × Fin n => descendPairFinite J Z (V r.1 ⊓ V r.2)
  have hc : ∀ r, CompactSpace (X r) := fun r => (hfin r).1
  have hs : ∀ r, QuasiSeparatedSpace (X r) := fun r => (hfin r).2.1
  have hp : ∀ r, LocallyOfFinitePresentation (x r) := fun r => (hfin r).2.2
  exact descendInitialStage i f hf (X := X) x a ha lo

#print axioms descendPairStage
end Q484.HeightFull
