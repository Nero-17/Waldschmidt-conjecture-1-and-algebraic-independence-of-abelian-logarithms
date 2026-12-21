import Q484.AddSection.FiniteTorsion
import Q484.AddBounds.VectorPower
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.AddSection
open Q484.Geometry Q484.Main Q484.AddBounds Q484.Projection.ProjectiveChart
noncomputable section
set_option maxHeartbeats 1600000

variable {K I L : Type} [Field K] [NormedField L] [Algebra K L] [Fintype I]
    {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs0 : ∀ i (u : fieldSource K ⟶ standardObject A e i), u ≫ standardMap A e i = 1 → u ≫ s i = 1)

open NumberField Filter

theorem pack_finite_padic_torsion [NumberField K]
    (he : e ≫ projection I K = A.variety.hom)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (hz : ∀ i (u : fieldSource K ⟶ standardObject A e i), u ≫ standardMap A e i = 1 → u ≫ s i = 1) :
    ∃ B : FinitePlace K → ℝ, (∀ v, 1 ≤ B v) ∧ (∀ᶠ v in cofinite, B v = 1) ∧
      ∀ (v : FinitePlace K) (t : ℝ), 0 < t →
      ∀ (p : ℕ) [Fact p.Prime] (F : Type) [NormedField F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F] [Algebra K F],
        (∀ z : K, ‖algebraMap K F z‖ = (v z)^t) →
        ∀ (Y : E.ambientPoints F) (c : MaxChart e (E.project _ Y)) (n : ℕ),
        n • Y = 0 → ¬ p ∣ n → ‖chartVector E e s Y c‖ ≤ (B v)^t := by
  obtain ⟨B,hB,ha,h⟩ := standard_vector_power E e he s hs
  refine ⟨B,hB,ha,?_⟩
  intro v t ht p _ F _ _ _ _ hv Y c n hx hn
  exact chart_padic_torsion E e s hz p
    (Real.rpow_nonneg (zero_le_one.trans (hB v)) _) (h v t ht F hv) Y c n hx hn
end
end Q484.AddSection
