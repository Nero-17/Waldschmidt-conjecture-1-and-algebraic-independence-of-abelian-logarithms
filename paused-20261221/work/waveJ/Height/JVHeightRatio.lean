import JUHeightRatio
import JSHeightLocalSpec
open CategoryTheory AlgebraicGeometry MvPolynomial
namespace Q484.Projection.ProjectiveChart
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {ι : Type} (K : Type) [Field K] (i : ι)
def jvGenerated : Prop :=
  Subring.closure (Set.range ((algebraMap ↥(grading ι K 0) (chartRing K i)).comp
    (constants ι K)) ∪ Set.range (jtRatio K i)) = ⊤
def jvChartEquiv (hgen : jvGenerated K i) :
    MvPolynomial {j : ι // j ≠ i} K ≃+* chartRing K i where
  toFun := jtChartMap K i
  invFun := juDehom K i
  left_inv := juRatioLeft K i
  right_inv := juRatioRight K i hgen
  map_mul' := map_mul (jtChartMap K i)
  map_add' := map_add (jtChartMap K i)
def jvSectionEquiv (hgen : jvGenerated K i) :
    MvPolynomial {j : ι // j ≠ i} K ≃+* Γ(space ι K, U K i) :=
  (jvChartEquiv K i hgen).trans (sectionEquiv K i)
theorem jvSectionEquiv_X (hgen : jvGenerated K i) (j : {j : ι // j ≠ i}) :
    jvSectionEquiv K i hgen (X j) = sectionEquiv K i (jtRatio K i j) :=
  congrArg (sectionEquiv K i) (jtChartMap_X K i j)
open Q484.Height.SegreChart
theorem jvLocalClosed {I J : Type} [DecidableEq I] [DecidableEq J]
    (a : I) (b : J) (hgen : jvGenerated K (a,b)) :
    ∃ g : Spec (.of (MvPolynomial ({u : I // u ≠ a} ⊕ {v : J // v ≠ b}) K)) ⟶
      (U K (a,b) : Scheme), IsClosedImmersion g ∧
      g ≫ (standardChartIso K (a,b)).hom = chartSpec K a b ≫
        Spec.map (CommRingCat.ofHom (jvChartEquiv K (a,b) hgen).symm.toRingHom) :=
  chartSpec_projective K a b (jvChartEquiv K (a,b) hgen).symm
end
end Q484.Projection.ProjectiveChart
