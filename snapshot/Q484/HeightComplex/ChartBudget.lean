import Q484.HeightComplex.ChartScaled

namespace Q484.Height
open ComplexFactor MvPolynomial Q484.Smooth Q484.Arch MarkedProjection
open Q484.CompareFull Q484.QuantTheta Q484.Main Q484.Mixed
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

variable {I : Type} [Fintype I] {K : I → Type} [∀ i, Fintype (K i)] {n m : ℕ}

def modeLinearCost (P₀ : Matrix (Fin n) (Fin n) ℂ) (q : ∀ i, K i → ℂ) : ℝ :=
  modeCost P₀ + ∑ i, (modeCost P₀ + ∑ j, ‖q i j‖)

def modeToricCount (K : I → Type) [∀ i, Fintype (K i)] : ℕ :=
  ∑ i, Fintype.card (K i)

theorem modeLinearBudget (P₀ : Matrix (Fin n) (Fin n) ℂ)
    (e : AnalyticIndex K ≃ Fin n) (w : BoundedFrequency n m) (q : ∀ i, K i → ℂ) :
    ‖modeCoeff P₀ w (e none)‖ +
      ∑ i, ‖adjustedB (modeB P₀ w e i) (modeH w e i) (q i)‖ ≤
        (m : ℝ) * modeLinearCost P₀ q := by
  rw [modeLinearCost, mul_add, Finset.mul_sum]
  refine add_le_add (modeCoeff_bound P₀ w _) (Finset.sum_le_sum fun i _ => ?_)
  rw [adjustedB, mul_add, Finset.mul_sum]
  refine (norm_add_le _ _).trans (add_le_add (modeCoeff_bound P₀ w _)
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)))
  rw [norm_mul, Complex.norm_intCast]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact_mod_cast (show |modeH w e i j| ≤ (m : ℤ) by
    rw [← Int.natCast_natAbs]
    exact_mod_cast modeH_bound w e i j)

theorem modeToricBudget (e : AnalyticIndex K ≃ Fin n) (w : BoundedFrequency n m) :
    (∑ i, ∑ j, (modeH w e i j).natAbs) ≤ m * modeToricCount K := by
  rw [modeToricCount, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa [Nat.mul_comm] using (Finset.sum_le_sum (s := Finset.univ)
    (f := fun j => (modeH w e i j).natAbs) (g := fun _ => m) (fun j _ => modeH_bound w e i j))

theorem markedLinear_eval_bound (A₀ : ℂ) (B : I → ℂ)
    (h : ∀ i, K i → ℤ) (q : ∀ i, K i → ℂ)
    (v : Unit × MarkedProjection.P K → ℂ) {L : ℝ}
    (hx : ‖v (x₀ K)‖ ≤ L) (hb : ∀ i, ‖v (b K i)‖ ≤ L) :
    ‖eval v (markedLinear A₀ B h q)‖ ≤
      (‖A₀‖ + ∑ i, ‖adjustedB (B i) (h i) (q i)‖) * L := by
  simp only [markedLinear, map_add, map_sum, map_mul, eval_C, eval_X]
  rw [add_mul, Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)))
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _)

theorem markedToric_eval_bound (e : AnalyticIndex K ≃ Fin n) (w : BoundedFrequency n m)
    (v : Unit × MarkedProjection.P K → ℂ) {W : ℝ} (hW : 1 ≤ W) (hv : ∀ j, ‖v j‖ ≤ W) :
    ‖eval v (markedToric (modeH w e))‖ ≤ W ^ (m * modeToricCount K) := by
  have hd : (markedToric (modeH w e)).totalDegree ≤ m * modeToricCount K :=
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
      torusPoly_degree (y K i) (yinv K i) (modeH w e i)).trans (modeToricBudget e w))
  have hm : simplexMass (markedToric (modeH w e)) ≤ 1 :=
    (simplexMass_prod _ _).trans (Finset.prod_le_one₀
      (fun _ _ => simplexMass_nonneg _) (fun i _ => torusPoly_mass (y K i) (yinv K i) (modeH w e i)))
  simpa only [MvPolynomial.map_id, one_mul] using
    (mapped_eval_le (RingHom.id ℂ) (markedToric (modeH w e)) (B := 1) hd hm hW v hv)

end
end Q484.Height
