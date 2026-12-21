import JAAHeightAssembly
import JAAHeightOpenPull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Q484.Height.SegreChart Q484.AddChange
namespace Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable (K : Type) [Field K] {n : ℕ}
    {S : Scheme.{0}} (p : space (Fin n) K ⟶ S)

theorem jabSegreFromPreimage
    (e : ∀ ij : Fin n × Fin n,
      (jointPivotOpen (pullback.fst p p) (pullback.snd p p) ij).toScheme ≅
        Spec (.of (MvPolynomial
          ({u : Fin n // u ≠ ij.1} ⊕ {v : Fin n // v ≠ ij.2}) K)))
    (s : pullback p p ⟶ space (Fin n × Fin n) K)
    (hpre : ∀ ij : Fin n × Fin n, s ⁻¹ᵁ U K ij =
      jointPivotOpen (pullback.fst p p) (pullback.snd p p) ij)
    (hs : ∀ ij, (jointPivotOpen (pullback.fst p p) (pullback.snd p p) ij).ι ≫ s =
      (e ij).hom ≫ chartSpec K ij.1 ij.2 ≫
        Spec.map (CommRingCat.ofHom (jyChartEquiv K ij).symm.toRingHom) ≫
        (standardChartIso K ij).inv ≫ (U K ij).ι) :
    IsClosedImmersion s := by
  have hi (ij : Fin n × Fin n) : ∃ d : pullback s (U K ij).ι ≅
      (jointPivotOpen (pullback.fst p p) (pullback.snd p p) ij).toScheme,
      d.hom ≫ (jointPivotOpen (pullback.fst p p) (pullback.snd p p) ij).ι =
        pullback.fst s (U K ij).ι := by
    obtain ⟨d, _, hd, _⟩ := openPullComparison s (U K ij) _ (hpre ij)
    exact ⟨d, hd⟩
  choose d hd using hi
  exact jaaSegreFromLocal K p e s d hd hs
end Q484.Projection.ProjectiveChart
