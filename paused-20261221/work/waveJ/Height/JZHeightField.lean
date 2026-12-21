import JSHeightDivision
import JQHeightCover

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj

namespace Q484.AddChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

theorem SilvermanGeometric.divisionAxesSameField {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (src : SilvermanGeometric A) :
    ∃ (n : ℕ) (e : A.variety.left ⟶ space (Fin n) K),
      IsClosedImmersion e ∧ e ≫ projection (Fin n) K = A.variety.hom ∧
      ∃ (h : A.pointsOver (AlgebraicClosure K) → ℝ) (C : ℝ),
        (∀ (m : ℕ) z, h (m • z) = (m : ℝ)^2 * h z) ∧
        ∀ P z T : A.pointsOver (AlgebraicClosure K), ∀ d m : ℕ,
          d ≠ 0 → m ≠ 0 → m • T = 0 → d • z = P + T →
          ∃ (a b : Fin n)
            (ha : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a)
            (hb : (-z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b)
            (L : IntermediateField K (AlgebraicClosure K)) (_ : NumberField L)
            (x y : Fin n → L) (w : Fin n × Fin n → L),
            x a = 1 ∧ y b = 1 ∧ w (a,b) = 1 ∧
            (∀ i, L.val (x i) = pivotRatios e a z ha i) ∧
            (∀ j, L.val (y j) = pivotRatios e b (-z) hb j) ∧
            (∀ i j, w (i,j) = x i * y j) ∧
            Height.logHeight w / Module.finrank ℚ L ≤
              (h P + h (-P)) / (d : ℝ)^2 + 2*C ∧
            Height.logHeight w / Module.finrank ℚ L ≤ max 0 (h P + h (-P)) + 2*C ∧
            Height.logHeight x / Module.finrank ℚ L ≤ max 0 (h P + h (-P)) + 2*C ∧
            Height.logHeight y / Module.finrank ℚ L ≤ max 0 (h P + h (-P)) + 2*C := by
  obtain ⟨n,e,closed,proj,h,C,q,bound⟩ := src.divisionWitnessAllCharts
  refine ⟨n,e,closed,proj,h,C,q,?_⟩
  intro P z T d m hd hm ht he
  obtain ⟨a,b,ha,hb,L,nL,w,hw,col,row,fac⟩ := segreChartFieldExists e z
  letI : NumberField L := nL
  have H := (bound P z T d m hd hm ht he).2 a b ha hb L L.val w
    (fun i j => by rw [hw, div_one, fac i j, map_mul, col, row])
  refine ⟨a,b,ha,hb,L,nL,(fun i => w (i,b)),(fun j => w (a,j)),w,
    hw,hw,hw,col,row,fac,H.1,H.2,?_,?_⟩
  · exact (div_le_div_of_nonneg_right
      (Height.logHeight_comp_le (fun i : Fin n => (i,b)) w)
      (Nat.cast_nonneg (Module.finrank ℚ L))).trans H.2
  · exact (div_le_div_of_nonneg_right
      (Height.logHeight_comp_le (fun j : Fin n => (a,j)) w)
      (Nat.cast_nonneg (Module.finrank ℚ L))).trans H.2

end Q484.AddChange
