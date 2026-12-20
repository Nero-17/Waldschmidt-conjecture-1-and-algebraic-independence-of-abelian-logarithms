import Q484.HeightPivotChange
import Q484.HeightPivotMap

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
namespace Q484.AddChange
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem pivot_overlap_sections {K F L I : Type} [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space I K) (i k : I)
    (σ : F →ₐ[K] AlgebraicClosure K) (τ : L →ₐ[K] AlgebraicClosure K)
    (x : A.pointsOver F) (y : A.pointsOver L) (z : A.pointsOver (AlgebraicClosure K))
    (hx : z.toMul.left = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.toMul.left)
    (hy : z.toMul.left = Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ y.toMul.left)
    (hi : x.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i)
    (hk : y.toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K k)
    (hzi : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K i)
    (hzk : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K k) :
    σ (pivotRatios e i x hi k) ≠ 0 ∧
    (∀ j, τ (pivotRatios e k y hk j) =
      σ (pivotRatios e i x hi j) / σ (pivotRatios e i x hi k)) ∧
    ∀ (d : ℕ) (s : Fin d → I),
      (σ (pivotRatios e i x hi k)) ^ d * (∏ a, τ (pivotRatios e k y hk (s a))) =
        ∏ a, σ (pivotRatios e i x hi (s a)) := by
  have hne : σ (pivotRatios e i x hi k) ≠ 0 := by
    rw [← pivotRatios_map e i σ x z hx hi hzi k]
    exact pivotRatios_ne_zero e i k z hzi hzk
  have trans (j : I) : σ (pivotRatios e i x hi k) * τ (pivotRatios e k y hk j) =
      σ (pivotRatios e i x hi j) := by
    rw [← pivotRatios_map e i σ x z hx hi hzi k,
      ← pivotRatios_map e k τ y z hy hk hzk j, ← pivotRatios_map e i σ x z hx hi hzi j]
    exact pivotRatios_change e i k z hzi hzk j
  refine ⟨hne, fun j => (eq_div_iff hne).mpr ?_, ?_⟩
  · rw [mul_comm, trans]
  · intro d s
    calc
      _ = ∏ a, (σ (pivotRatios e i x hi k) * τ (pivotRatios e k y hk (s a))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = _ := Finset.prod_congr rfl (fun a _ => trans (s a))

end Q484.AddChange
