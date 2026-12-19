import Q484.HeightFull.DescendStageEdge
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem descendTriplePoint {R S T D X : Scheme.{0}} (β : S ⟶ R)
    (z : T ⟶ R) (v : D ⟶ R) (A : T.Opens)
    (χ : X ⟶ S) (r : X ⟶ T) (hr : r ≫ z = χ ≫ β)
    (l : X ⟶ A.toScheme) (hl : l ≫ A.ι = r)
    (q : X ⟶ D) (hq : q ≫ v = χ ≫ β) :
    let u := A.ι ≫ z
    let x := pullback.fst u v ≫ u
    ∃ g : X ⟶ pullback β x, g ≫ pullback.fst β x = χ ∧
      g ≫ pullback.snd β x ≫ pullback.fst u v ≫ A.ι = r ∧
      g ≫ pullback.snd β x ≫ pullback.snd u v = q := by
  intro u x
  have hlu : l ≫ u = χ ≫ β := by unfold u; rw [← Category.assoc,hl,hr]
  let a := pullback.lift l q (hlu.trans hq.symm)
  have ha : χ ≫ β = a ≫ x := by
    unfold x a
    rw [← Category.assoc,pullback.lift_fst,hlu]
  refine ⟨pullback.lift _ _ ha,pullback.lift_fst _ _ ha,?_,?_⟩
  · rw [pullback.lift_snd_assoc]
    unfold a
    rw [pullback.lift_fst_assoc,hl]
  · rw [pullback.lift_snd_assoc]
    exact pullback.lift_snd _ _ (hlu.trans hq.symm)

theorem descendTripleBase {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {W B : Over (Spec (.of K))} {Z : Over (Spec (.of R))}
    (e : B ≅ (Over.pullback (goodOpenSpec R K)).obj Z)
    (a b : W ⟶ B)
    (h : (a ≫ e.hom).left ≫ pullback.fst Z.hom (goodOpenSpec R K) =
      (b ≫ e.hom).left ≫ pullback.fst Z.hom (goodOpenSpec R K)) : a = b := by
  apply (cancel_mono e.hom).mp
  apply Over.OverMorphism.ext
  apply pullback.hom_ext h
  exact (Over.w (a ≫ e.hom)).trans (Over.w (b ≫ e.hom)).symm

#print axioms descendTriplePoint
#print axioms descendTripleBase
end Q484.HeightFull
