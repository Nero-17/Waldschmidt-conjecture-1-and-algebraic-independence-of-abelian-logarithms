import JPHeightDivision
import JQHeightCover

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj

namespace Q484.AddChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

/-- For each base point the last bound works simultaneously for every
division index, torsion correction, chart and field of representation. -/
theorem SilvermanGeometric.divisionWitnessAllCharts {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (src : SilvermanGeometric A) :
    ∃ (n : ℕ) (e : A.variety.left ⟶ space (Fin n) K),
      IsClosedImmersion e ∧ e ≫ projection (Fin n) K = A.variety.hom ∧
      ∃ (h : A.pointsOver (AlgebraicClosure K) → ℝ) (C : ℝ),
        (∀ (m : ℕ) z, h (m • z) = (m : ℝ)^2 * h z) ∧
        ∀ P z T : A.pointsOver (AlgebraicClosure K), ∀ d m : ℕ,
          d ≠ 0 → m ≠ 0 → m • T = 0 → d • z = P + T →
          (∃ (a b : Fin n)
            (ha : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a)
            (hb : (-z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b)
            (L : IntermediateField K (AlgebraicClosure K)) (_ : NumberField L)
            (w : Fin n × Fin n → L), w (a,b) = 1 ∧
            (∀ i j, L.val (w (i,j)) =
              pivotRatios e a z ha i * pivotRatios e b (-z) hb j) ∧
            Height.logHeight w / Module.finrank ℚ L ≤ max 0 (h P + h (-P)) + 2*C) ∧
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
  obtain ⟨n,e,closed,proj,h,C,q,bound⟩ := src.segreDivisionAllCharts
  refine ⟨n,e,closed,proj,h,C,q,?_⟩
  intro P z T d m hd hm ht he
  have H := bound P z T d m hd hm ht he
  refine ⟨?_, H⟩
  obtain ⟨a,b,ha,hb,L,nL,w,hw,col,row,fac⟩ := segreChartFieldExists e z
  letI : NumberField L := nL
  have ratios (i j : Fin n) : L.val (w (i,j)) =
      pivotRatios e a z ha i * pivotRatios e b (-z) hb j := by
    rw [fac i j, map_mul, col, row]
  refine ⟨a,b,ha,hb,L,nL,w,hw,ratios,?_⟩
  exact (H a b ha hb L L.val w (fun i j => by rw [hw, div_one, ratios])).2
end Q484.AddChange
