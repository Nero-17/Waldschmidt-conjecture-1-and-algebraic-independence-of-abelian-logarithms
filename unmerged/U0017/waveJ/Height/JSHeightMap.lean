import Q484.HeightPivotMap
import Q484.HeightPivotChange
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
set_option backward.isDefEq.respectTransparency false
theorem segrePivot_geometric_map {K F I : Type} [Field K] [Field F]
    [Algebra K F] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space I K) (σ : F →ₐ[K] AlgebraicClosure K)
    (p q : A.pointsOver F) (u v : A.pointsOver (AlgebraicClosure K))
    (hp : u.toMul.left = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ p.toMul.left)
    (hq : v.toMul.left = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ q.toMul.left)
    (a b c d : I)
    (ha : p.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K a)
    (hb : q.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K b)
    (hc : p.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K c)
    (hd : q.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K d)
    (hu : u.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a)
    (hv : v.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b) :
    (∀ i j, pivotRatios e a u hu i * pivotRatios e b v hv j =
      σ (pivotRatios e a p ha i * pivotRatios e b q hb j)) ∧
    pivotRatios e a u hu c * pivotRatios e b v hv d ≠ 0 := by
  have h (i j : I) : pivotRatios e a u hu i * pivotRatios e b v hv j =
      σ (pivotRatios e a p ha i * pivotRatios e b q hb j) := by
    rw [pivotRatios_map e a σ p u hp ha hu i,
      pivotRatios_map e b σ q v hq hb hv j, map_mul]
  refine ⟨h, ?_⟩
  rw [h]
  exact (map_eq_zero_iff σ σ.injective).not.mpr
    (mul_ne_zero (pivotRatios_ne_zero e a c p ha hc)
      (pivotRatios_ne_zero e b d q hb hd))
end Q484.AddChange
