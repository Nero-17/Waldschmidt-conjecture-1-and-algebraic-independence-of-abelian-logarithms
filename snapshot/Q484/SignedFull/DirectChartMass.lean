import Q484.HeightComplex.GridNodeMass
import Q484.HeightFull.ChartArgument
import Q484.Quant.Support

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Smooth Q484.Crystal MvPolynomial
open scoped Classical
variable {F I J V : Type} [Field F] [CharZero F]
set_option maxHeartbeats 2200000

theorem directChartArgumentMass (σ : F →ₐ[ℚ] ℂ) (row col : J → I) (scale : ℕ)
    (u : Option (MarkIndex I J)) :
    simplexMass (MvPolynomial.map σ.toRingHom
      (chartArgument row col scale (X : MarkParam I J → MvPolynomial (MarkParam I J) F) u)) ≤
      max 1 (3*(scale:ℝ)) := by
  have hscale : simplexMass (scale : MvPolynomial (MarkParam I J) ℂ) ≤ (scale:ℝ) := by
    simpa using (simplexMass_C (ι := MarkParam I J) (scale:ℂ))
  have hprod (i j : MarkParam I J) :
      simplexMass (X i * X j : MvPolynomial (MarkParam I J) ℂ) ≤ 1 := by
    exact (simplexMass_mul _ _).trans ((mul_le_mul (simplexMass_X i) (simplexMass_X j)
      (simplexMass_nonneg _) zero_le_one).trans (by norm_num))
  apply le_trans _ (le_max_right ..)
  rcases u with _ | (i|j)
  · simp [chartArgument,simplexMass]
  · simp only [chartArgument,map_mul,map_natCast,map_X]
    exact (simplexMass_mul _ _).trans ((mul_le_mul hscale (simplexMass_X _)
      (simplexMass_nonneg _) (Nat.cast_nonneg _)).trans (by linarith))
  · simp only [chartArgument,map_mul,map_natCast,map_X,map_add,map_sub]
    refine (simplexMass_mul _ _).trans ((mul_le_mul hscale ?_
      (simplexMass_nonneg _) (Nat.cast_nonneg _)).trans (le_of_eq (mul_comm _ 3)))
    exact (simplexMass_sub _ _).trans ((add_le_add
      ((simplexMass_add _ _).trans (add_le_add (simplexMass_X _) (hprod _ _)))
      (hprod _ _)).trans (by norm_num))

theorem directChartMass [Fintype V] (σ : F →ₐ[ℚ] ℂ) (row col : J → I) (scale : ℕ)
    (idx : V → Option (MarkIndex I J)) (P : MvPolynomial V F) {deg : ℕ} {B : ℝ}
    (hdeg : P.totalDegree ≤ deg) (hcoeff : ∀ m, ‖σ (P.coeff m)‖ ≤ B) :
    nodeMass σ 1 (chartSubstitution row col scale idx P) ≤
      ((deg:ℝ)+1)^Fintype.card V * B * (max 1 (3*(scale:ℝ)))^deg := by
  let Z := chartArgument row col scale (X : MarkParam I J → MvPolynomial (MarkParam I J) F) ∘ idx
  have hs : (P.support.card:ℝ) ≤ ((deg:ℝ)+1)^Fintype.card V := by
    exact_mod_cast Q484.Quant.supportCardBound P hdeg
  have hB := (norm_nonneg _).trans (hcoeff 0)
  rw [gridNodeSimplex,chartSubstitution]
  conv_lhs => rw [P.as_sum,map_sum,map_sum]
  refine (simplexMass_sum _ _).trans ((Finset.sum_le_sum
    (g := fun _ => B * (max 1 (3*(scale:ℝ)))^deg) ?_).trans ?_)
  · intro m hm
    rw [aeval_monomial]
    change simplexMass (MvPolynomial.map σ.toRingHom
      (C (P.coeff m) * ∏ i ∈ m.support, Z i ^ m i)) ≤ _
    rw [map_mul,map_C,map_prod]
    refine (simplexMass_mul _ _).trans (mul_le_mul ((simplexMass_C _).trans (hcoeff m))
      ?_ (simplexMass_nonneg _) hB)
    refine (simplexMass_prod _ _).trans ?_
    calc
      _ ≤ ∏ i ∈ m.support, max 1 (3*(scale:ℝ)) ^ m i := by
        refine Finset.prod_le_prod₀ (fun _ _ => simplexMass_nonneg _) fun i _ => ?_
        rw [map_pow]
        exact (simplexMass_pow _ _).trans (pow_le_pow_left₀ (simplexMass_nonneg _)
          (directChartArgumentMass σ row col scale (idx i)) _)
      _ ≤ _ := by
        rw [Finset.prod_pow_eq_pow_sum]
        exact pow_le_pow_right₀ (le_max_left ..) ((le_totalDegree hm).trans hdeg)
  · rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (by positivity)

#print axioms directChartMass
end Q484.Signed.Direct
