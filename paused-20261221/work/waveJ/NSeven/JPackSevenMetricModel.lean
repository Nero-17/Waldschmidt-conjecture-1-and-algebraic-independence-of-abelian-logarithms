import JPackSevenFixedModel
import JPackSevenDistanceNorm
open Q484.PackSeven

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem corpet_of_finite_model_distance
    (model : ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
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
        ∃ (k : ℕ) (g : Fin k → (MvPolynomial I (valuationSubring p L) ⧸ D))
          (dist : A.pointsOver L → ℝ) (c C : ℝ), 0 < c ∧
        (∀ l, g l ∈ JPGeoSatIdeal (Ideal.Quotient.mk D (MvPolynomial.C ρ))
          (Ideal.span (Set.range (fun _ : Unit => Ideal.Quotient.mk D (MvPolynomial.X i))))) ∧
        ∀ (P : ℕ → A.pointsOver L),
        (∀ n, ∃ m : ℕ, 0 < m ∧ m • P n = 0) →
        ∀ (hj : ∀ n, inChart ((P n).toMul.left ≫ f) j),
        ∀ a : ℕ → I → valuationSubring p L,
        (∀ n k, (a n k : L) = affineCoord ((P n).toMul.left ≫ f) j (hj n) k) →
        ∀ hD : ∀ n, ∀ x ∈ D, MvPolynomial.aeval (a n) x = 0,
        (∀ n, 0 ≤ dist (P n)) ∧
        (∀ n, ∃ l, c * dist (P n) ≤ ‖(chartEval (a n) D (hD n) (g l) : L)‖) ∧
        (∀ n l, ‖(chartEval (a n) D (hD n) (g l) : L)‖ ≤ C * dist (P n)) ∧
        (Tendsto (fun n => dist (P n)) atTop (𝓝 0) →
          ∀ᶠ n in atTop, ¬ inChart ((P n).toMul.left ≫ f) i)) :
    corpetReduction := by
  apply corpet_of_fixed_chart_model
  intro p hp L hL hzero halg hcomp hclosed dense K hK hKL M hfin hKM ht A I hI f hf hproj i j S
  obtain ⟨D,ρ,hρ,hsmall,hD,k,g,d,c,C,hc,hg,hctrl⟩ := model p L dense K M A I f hproj i j
  refine ⟨D,ρ,hρ,hsmall,hD,?_⟩
  intro P tors hj a ha he lim
  obtain ⟨hn,hl,hu,hcor⟩ := hctrl P tors hj a ha he
  apply hcor
  apply (finite_distance_iff
    (fun n l => ‖(chartEval (a n) D (he n) (g l) : L)‖)
    (fun n => d (P n)) c C hc (fun _ _ => norm_nonneg _) hn hl hu).mp
  intro l
  simpa only [reductionDistance_eq] using lim (g l) (hg l)

end Q484.Main
