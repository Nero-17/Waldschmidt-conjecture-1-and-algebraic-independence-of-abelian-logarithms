import JMHeightDivision
import JLHeightChart

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj

namespace Q484.AddChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

/-- For each base point the last bound works simultaneously for every
division index, torsion correction, chart and field of representation. -/
theorem SilvermanGeometric.segreDivisionAllCharts {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (src : SilvermanGeometric A) :
    ∃ (n : ℕ) (e : A.variety.left ⟶ space (Fin n) K),
      IsClosedImmersion e ∧ e ≫ projection (Fin n) K = A.variety.hom ∧
      ∃ (h : A.pointsOver (AlgebraicClosure K) → ℝ) (C : ℝ),
        (∀ (m : ℕ) z, h (m • z) = (m : ℝ)^2 * h z) ∧
        ∀ P z T : A.pointsOver (AlgebraicClosure K), ∀ d m : ℕ,
          d ≠ 0 → m ≠ 0 → m • T = 0 → d • z = P + T →
          ∀ (a b : Fin n)
            (ha : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a)
            (hb : (-z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b)
            (F : Type) [Field F] [NumberField F] [Algebra K F]
            (σ : F →ₐ[K] AlgebraicClosure K) (x : Fin n × Fin n → F),
            (∀ i j, σ (x (i,j) / x (a,b)) =
              pivotRatios e a z ha i * pivotRatios e b (-z) hb j) →
            Height.logHeight x / Module.finrank ℚ F ≤
                (h P + h (-P)) / (d : ℝ)^2 + 2*C ∧
            Height.logHeight x / Module.finrank ℚ F ≤
                max 0 (h P + h (-P)) + 2*C := by
  obtain ⟨n,e,closed,proj,h,C,quad,comparison⟩ := src.segreDivisionUpper
  refine ⟨n,e,closed,proj,h,C,quad,?_⟩
  intro P z T d m hd hm ht he a b ha hb F _ _ _ σ x hx
  obtain ⟨c,f,hc,hf,L,nL,w,hw,ratios,bound⟩ := comparison z
  have hw' : ∀ i j, L.val (w (i,j) / w (c,f)) =
      pivotRatios e c z hc i * pivotRatios e f (-z) hf j := by
    intro i j
    rw [hw, div_one]
    exact ratios i j
  rw [segreChartHeight_independent e z a b c f ha hb hc hf σ L.val x w hx hw']
  have sharp := bound P T d m hd hm ht he
  refine ⟨sharp, sharp.trans (add_le_add ?_ le_rfl)⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
  have hs : (1 : ℝ) ≤ (d : ℝ)^2 := one_le_pow₀ hd1
  apply (div_le_iff₀ (zero_lt_one.trans_le hs)).2
  exact (le_max_right 0 (h P + h (-P))).trans
    (le_mul_of_one_le_right (le_max_left _ _) hs)

end Q484.AddChange
