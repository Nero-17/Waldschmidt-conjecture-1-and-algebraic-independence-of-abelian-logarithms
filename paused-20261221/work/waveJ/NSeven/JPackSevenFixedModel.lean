import JPackSevenIntegralChart
import JPackSevenModelTendsto
open Q484.PackSeven

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem corpet_of_fixed_chart_model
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
        ∀ (P : ℕ → A.pointsOver L),
        (∀ n, ∃ m : ℕ, 0 < m ∧ m • P n = 0) →
        ∀ (hj : ∀ n, inChart ((P n).toMul.left ≫ f) j),
        ∀ a : ℕ → I → valuationSubring p L,
        (∀ n k, (a n k : L) = affineCoord ((P n).toMul.left ≫ f) j (hj n) k) →
        ∀ hD : ∀ n, ∀ x ∈ D, MvPolynomial.aeval (a n) x = 0,
        (∀ x ∈ JPGeoSatIdeal (Ideal.Quotient.mk D (MvPolynomial.C ρ))
            (Ideal.span (Set.range (fun _ : Unit => Ideal.Quotient.mk D (MvPolynomial.X i)))),
          Tendsto (fun n => reductionDistance p L (chartEval (a n) D (hD n) x : L)
            (chartEval (a n) D (hD n) x).property) atTop (𝓝 0)) →
          ∀ᶠ n in atTop, ¬ inChart ((P n).toMul.left ≫ f) i) :
    corpetReduction := by
  apply corpet_of_integral_chart
  intro p hp L hL hzero halg hcomp hclosed dense K hK hKL M hfin hKM ht A I hI f hf hproj i j
  intro P tors hj integral a ha S E hE
  obtain ⟨D,ρ,hρ,_,hD,hcor⟩ := model p L dense K M A I f hproj i j
  have h : D ≤ E := chart_equations_le (S := S) D hD
  refine ⟨ρ,hρ,?_⟩
  intro lim
  exact hcor P tors hj a ha (fun n t ht => hE n t (h ht))
    (chart_model_tendsto p L a D E h hE (MvPolynomial.C ρ) (MvPolynomial.X i) lim)

end Q484.Main
