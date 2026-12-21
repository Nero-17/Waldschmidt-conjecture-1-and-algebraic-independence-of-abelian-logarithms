import JVHeightRatio

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Q484.Height.SegreChart

namespace Q484.Projection.ProjectiveChart
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {I J : Type} [DecidableEq I] [DecidableEq J] (K : Type) [Field K]

theorem jyLocalClosed {S T : Scheme.{0}} (p : S ⟶ T)
    (a : I) (b : J) (hgen : jvGenerated K (a,b))
    (e : S ≅ Spec (.of (MvPolynomial ({u : I // u ≠ a} ⊕ {v : J // v ≠ b}) K)))
    (d : T ≅ (U K (a,b) : Scheme))
    (h : p ≫ d.hom ≫ (standardChartIso K (a,b)).hom =
      e.hom ≫ chartSpec K a b ≫
        Spec.map (CommRingCat.ofHom (jvChartEquiv K (a,b) hgen).symm.toRingHom)) :
    IsClosedImmersion p := by
  obtain ⟨g, hg, hgd⟩ := jvLocalClosed K a b hgen
  letI : IsClosedImmersion g := hg
  have he : p ≫ d.hom = e.hom ≫ g := by
    apply (cancel_mono (standardChartIso K (a,b)).hom).1
    rw [Category.assoc, Category.assoc, hgd]
    exact h
  have hp : p = e.hom ≫ g ≫ d.inv := by
    rw [← Category.assoc, ← he, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hp]
  infer_instance

theorem jyGlobalClosed {S T : Scheme.{0}} (f : S ⟶ T) (𝒰 : T.OpenCover)
    (a : 𝒰.I₀ → I) (b : 𝒰.I₀ → J)
    (hgen : ∀ i, jvGenerated K (a i,b i))
    (e : ∀ i, pullback f (𝒰.f i) ≅ Spec (.of (MvPolynomial
      ({u : I // u ≠ a i} ⊕ {v : J // v ≠ b i}) K)))
    (d : ∀ i, 𝒰.X i ≅ (U K (a i,b i) : Scheme))
    (h : ∀ i, pullback.snd f (𝒰.f i) ≫ (d i).hom ≫ (standardChartIso K (a i,b i)).hom =
      (e i).hom ≫ chartSpec K (a i) (b i) ≫
        Spec.map (CommRingCat.ofHom (jvChartEquiv K (a i,b i) (hgen i)).symm.toRingHom)) :
    IsClosedImmersion f := by
  apply IsZariskiLocalAtTarget.of_openCover 𝒰
  intro i
  exact jyLocalClosed K (pullback.snd f (𝒰.f i)) (a i) (b i) (hgen i) (e i) (d i) (h i)

end
end Q484.Projection.ProjectiveChart
