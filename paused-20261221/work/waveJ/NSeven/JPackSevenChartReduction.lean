import JPackSevenQuotientEval
open Q484.PackSeven

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem corpet_of_chart_equations
    (model : ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L],
    Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∀ (K : Type) [Field K] [Algebra K L] (M : IntermediateField ℚ_[p] L)
      [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
      (A : AbelianVariety K) (I : Type) [Fintype I]
      (f : A.variety.left ⟶ space I K) [IsClosedImmersion f],
      f ≫ projection I K = A.variety.hom →
      ∀ (i j : I) (P : ℕ → A.pointsOver L),
      (∀ n, ∃ m : ℕ, 0 < m ∧ m • P n = 0) →
      ∀ (hj : ∀ n, inChart ((P n).toMul.left ≫ f) j),
      (∀ n k, ‖affineCoord ((P n).toMul.left ≫ f) j (hj n) k‖ ≤ 1) →
      ∀ a : ℕ → I → valuationSubring p L,
      (∀ n k, (a n k : L) = affineCoord ((P n).toMul.left ≫ f) j (hj n) k) →
      ∃ (D : Ideal (MvPolynomial I (valuationSubring p L)))
        (hD : ∀ n, ∀ x ∈ D, MvPolynomial.aeval (a n) x = 0)
        (ρ : valuationSubring p L), (ρ : L) ≠ 0 ∧
        ((∀ x ∈ JPGeoSatIdeal (Ideal.Quotient.mk D (MvPolynomial.C ρ))
            (Ideal.span (Set.range (fun _ : Unit => Ideal.Quotient.mk D (MvPolynomial.X i)))),
          Tendsto (fun n => reductionDistance p L (chartEval (a n) D (hD n) x : L)
            (chartEval (a n) D (hD n) x).property) atTop (𝓝 0)) →
          ∀ᶠ n in atTop, ¬ inChart ((P n).toMul.left ≫ f) i)) :
    corpetReduction := by
  apply corpet_of_saturated_model
  intro p hp L hL hzero halg hcomp hclosed dense K hK hKL M hfin hKM ht A I hI f hf hproj i j
  intro P tors hj integral
  let a : ℕ → I → valuationSubring p L := fun n k =>
    ⟨affineCoord ((P n).toMul.left ≫ f) j (hj n) k, integral n k⟩
  obtain ⟨D,hD,ρ,hρ,hcor⟩ :=
    model p L dense K M A I f hproj i j P tors hj integral a (fun _ _ => rfl)
  refine ⟨CommRingCat.of (MvPolynomial I (valuationSubring p L) ⧸ D),
    fun n => chartEval (a n) D (hD n), Ideal.Quotient.mk D (MvPolynomial.C ρ),
    Ideal.Quotient.mk D (MvPolynomial.X i), ‖(ρ : L)‖, norm_pos_iff.mpr hρ, ?_, ?_, hcor⟩
  · exact Eventually.of_forall fun n =>
      congrArg (fun t : valuationSubring p L => ‖(t : L)‖) (chartEval_C (a n) D (hD n) ρ)
  · intro n
    exact congrArg (fun t : valuationSubring p L => (t : L)) (chartEval_X (a n) D (hD n) i)

end Q484.Main
