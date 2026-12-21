import Q484.AddChange.Pivot

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart

namespace Q484.AddChange
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

theorem pivotRatios_map {K F I : Type} [Field K] [Field F] [Algebra K F]
    {A : AbelianVariety K} (e : A.variety.left ⟶ space I K) (a : I)
    (σ : F →ₐ[K] AlgebraicClosure K)
    (y : A.pointsOver F) (z : A.pointsOver (AlgebraicClosure K))
    (hcomp : z.toMul.left = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ y.toMul.left)
    (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K a)
    (hz : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a)
    (i : I) : pivotRatios e a z hz i = σ (pivotRatios e a y hy i) := by
  have heq : z = Additive.ofMul (changeArrow σ ≫ y.toMul) := by
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    exact hcomp
  subst z
  unfold pivotRatios
  exact (change_eval σ (e ⁻¹ᵁ U K a) y.toMul hy hz
    (e.app (U K a) (sectionEquiv K a (ratio K a i)))).symm

end Q484.AddChange
