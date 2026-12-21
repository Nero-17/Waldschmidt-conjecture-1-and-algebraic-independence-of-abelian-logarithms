import JZHeightStandard
import JZHeightCover
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Q484.Height.SegreChart Q484.AddChange
namespace Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable (K : Type) [Field K] {n : ℕ}
    {S : Scheme.{0}} (p : space (Fin n) K ⟶ S)

theorem jaaSegreFromLocal
    (e : ∀ ij : Fin n × Fin n,
      (jointPivotOpen (pullback.fst p p) (pullback.snd p p) ij).toScheme ≅
        Spec (.of (MvPolynomial
          ({u : Fin n // u ≠ ij.1} ⊕ {v : Fin n // v ≠ ij.2}) K)))
    (s : pullback p p ⟶ space (Fin n × Fin n) K)
    (d : ∀ ij : Fin n × Fin n, pullback s (U K ij).ι ≅
      (jointPivotOpen (pullback.fst p p) (pullback.snd p p) ij).toScheme)
    (hd : ∀ ij, (d ij).hom ≫ (jointPivotOpen (pullback.fst p p)
      (pullback.snd p p) ij).ι = pullback.fst s (U K ij).ι)
    (hs : ∀ ij, (jointPivotOpen (pullback.fst p p) (pullback.snd p p) ij).ι ≫ s =
      (e ij).hom ≫ chartSpec K ij.1 ij.2 ≫
        Spec.map (CommRingCat.ofHom (jyChartEquiv K ij).symm.toRingHom) ≫
        (standardChartIso K ij).inv ≫ (U K ij).ι) :
    IsClosedImmersion s := by
  refine jzStandardSegreClosed K p s (fun ij => d ij ≪≫ e ij) ?_
  intro ij
  have h : pullback.snd s (U K ij).ι =
      (d ij).hom ≫ (e ij).hom ≫ chartSpec K ij.1 ij.2 ≫
        Spec.map (CommRingCat.ofHom (jyChartEquiv K ij).symm.toRingHom) ≫
        (standardChartIso K ij).inv := by
    apply (cancel_mono (U K ij).ι).1
    rw [← pullback.condition, ← hd ij, Category.assoc, hs ij]
    simp only [Category.assoc]
  rw [h]
  simp only [Iso.trans_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
end Q484.Projection.ProjectiveChart
