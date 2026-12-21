import JPackSevenBaseChart
open Q484.PackSeven

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def N7BaseChartInput : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L],
    Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∀ (K : Type) [Field K] [Algebra K L] (M : IntermediateField ℚ_[p] L)
      [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
      (A : AbelianVariety K) (I : Type) [Fintype I]
      (f : A.variety.left ⟶ space I K) [IsClosedImmersion f],
      f ≫ projection I K = A.variety.hom →
      ∀ (i j : I),
      let S := {v : I → valuationSubring p L | ∃ (Q : A.pointsOver L)
        (h : inChart (Q.toMul.left ≫ f) j),
        ∀ k, (v k : L) = affineCoord (Q.toMul.left ≫ f) j h k}
      ∃ (D : Ideal (MvPolynomial I (valuationSubring p L)))
        (ρ : valuationSubring p L), (ρ : L) ≠ 0 ∧ ‖(ρ : L)‖ < 1 ∧
        (∀ v ∈ S, ∀ x ∈ D, MvPolynomial.aeval v x = 0) ∧
        ∃ (k : ℕ) (g : Fin (k+1) → (MvPolynomial I (valuationSubring p L) ⧸ D))
          (dist : A.pointsOver L → ℝ),
        finite_chart_presentation M ρ ((Ideal.Quotient.mk D).comp MvPolynomial.C)
          (Ideal.Quotient.mk D (MvPolynomial.X i)) g (
        ∀ (P : ℕ → A.pointsOver L),
        (∀ n, ∃ m : ℕ, 0 < m ∧ m • P n = 0) →
        ∀ (hj : ∀ n, inChart ((P n).toMul.left ≫ f) j),
        ∀ a : ℕ → I → valuationSubring p L,
        (∀ n k, (a n k : L) = affineCoord ((P n).toMul.left ≫ f) j (hj n) k) →
        ∀ hD : ∀ n, ∀ x ∈ D, MvPolynomial.aeval (a n) x = 0,
        (∀ n, dist (P n) = Finset.univ.sup' Finset.univ_nonempty
          (fun l => ‖(chartEval (a n) D (hD n) (g l) : L)‖)) ∧
        (Tendsto (fun n => dist (P n)) atTop (𝓝 0) →
          ∀ᶠ n in atTop, ¬ inChart ((P n).toMul.left ≫ f) i))

theorem n7_finite_of_base (model : N7BaseChartInput) : N7FiniteChartInput := by
  intro p hp L hL hzero halg hcomp hclosed dense K hK hKL M hfin hKM ht A I hI f hf hproj i j
  obtain ⟨D,ρ,hρ,hsmall,hD,k,g,d,geometry⟩ := model p L dense K M A I f hproj i j
  obtain ⟨hg,hctrl⟩ := finite_chart_presentation.apply_flat geometry
  refine ⟨D,ρ,hρ,hsmall,hD,k+1,g,d,1,1,one_pos,hg,?_⟩
  intro P tors hj a ha he
  obtain ⟨hd,hcor⟩ := hctrl P tors hj a ha he
  have hspec (n : ℕ) := model_max_spec
    (fun l => ‖(chartEval (a n) D (he n) (g l) : L)‖)
    (fun _ => norm_nonneg _) (d (P n)) (hd n)
  exact ⟨fun n => (hspec n).1, fun n => (hspec n).2.1, fun n => (hspec n).2.2, hcor⟩

theorem n7_base_for_n40 (model : N7BaseChartInput) : corpetModel :=
  n7_model_for_n40 (n7_finite_of_base model)

end Q484.Main
