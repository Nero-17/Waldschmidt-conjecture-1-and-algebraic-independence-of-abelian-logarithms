import Q484.MixedFull.TrueGridReceiving
import Q484.MixedFull.TrueTowerValues

namespace Q484.Mixed
open NumberField Q484.Local Q484.AddChange Q484.Smooth
open scoped Classical
set_option maxHeartbeats 3000000
variable {F : Type} [Field F] [NumberField F]

theorem firstCost (J d : ℕ) (L : ℝ)
    (f₁ β : FinitePlace F → ℝ) (a₁ : InfinitePlace F → ℝ)
    {H G : ℝ} (ha₁ : ∀ v, 0 ≤ a₁ v)
    (h₁ : ∀ s, coefficientCost s f₁ a₁ ≤ H)
    (hβ : ∀ s, coefficientCost s β (fun _ => 0) ≤ G) :
    ∀ s, coefficientCost s
      (fun v => f₁ v + β v * d + Real.log ((v (J.factorial : F))⁻¹)) (fun _ => L) ≤
        H + G * d + Real.log (J.factorial : ℝ) + L := by
  intro s
  have h₀ : coefficientCost s f₁ (fun _ => 0) ≤ H := by
    refine le_trans ?_ (h₁ s)
    unfold coefficientCost
    refine add_le_add le_rfl (Finset.sum_le_sum fun v _ => ?_)
    exact mul_le_mul_of_nonneg_left (ha₁ v) (by positivity)
  have hβ' : coefficientCost s (fun v => β v * d) (fun _ => 0) ≤ G * d := by
    have h := mul_le_mul_of_nonneg_right (hβ s) (Nat.cast_nonneg d)
    simp only [coefficientCost,mul_zero,Finset.sum_const_zero,add_zero,Finset.sum_mul] at h ⊢
    exact le_trans (le_of_eq (Finset.sum_congr rfl fun _ _ => by ring)) h
  have hJ : coefficientCost s (fun v => Real.log ((v (J.factorial : F))⁻¹)) (fun _ => L) ≤
      Real.log (J.factorial : ℝ) + L := by
    rw [coefficientCost,← Finset.sum_mul,infinite_weight_normalized,one_mul]
    exact add_le_add (integerCost_le J.factorial (Nat.factorial_pos _) s) le_rfl
  have h := add_le_add (add_le_add h₀ hβ') hJ
  rw [← coefficientCost_add,← coefficientCost_add] at h
  simpa only [zero_add,add_assoc] using h

theorem pureFiniteExp (v : FinitePlace F) (J : ℕ) (x : ℝ) :
    Real.exp x * (v (J.factorial : F))⁻¹ =
      Real.exp (x + Real.log ((v (J.factorial : F))⁻¹)) := by
  have hv : 0 < v (J.factorial : F) := v.val.pos (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [Real.exp_add,Real.exp_log (inv_pos.mpr hv)]

theorem pureArchExp (l J m : ℕ) (x : ℝ) :
    (Fintype.card (JetIndex l (J+1)) : ℝ) * (Real.exp x * (max 1 (m:ℝ))^J) =
      Real.exp (Real.log (Fintype.card (JetIndex l (J+1)) : ℝ) + (x + J * Real.log (max 1 (m:ℝ)))) := by
  let _ : Nonempty (JetIndex l (J+1)) := ⟨⟨fun _ => 0, by simp [jetDegree]⟩⟩
  rw [Real.exp_add,Real.exp_add,Real.exp_nat_mul,
    Real.exp_log (by positivity : 0 < (Fintype.card (JetIndex l (J+1)) : ℝ)),
    Real.exp_log (by positivity : 0 < max 1 (m:ℝ))]

#print axioms firstCost
#print axioms pureArchExp
end Q484.Mixed

