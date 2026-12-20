import Q484.MixedFull.MarkedWeightHeight
import Q484.MixedFull.MarkedDirections
namespace Q484.Mixed
open MvPolynomial Q484.Main
open scoped Classical
set_option maxHeartbeats 1800000

variable {I T F V : Type} [Fintype V] [Fintype I] [Fintype T] [Field F] [NumberField F]
    {d : ℕ}

theorem markedWeightArch (σ : F →+* ℂ) (a : T → ℤ) (t : Fin d) (w : Fin d → ℤ)
    {A : ℝ} (ha : (∑ r, |(a r : ℝ)|) ≤ A) (hw : ∀ i, |(w i : ℝ)| ≤ A)
    (i : Fin d) (m : (I ⊕ T) →₀ ℕ) :
    ‖σ ((markedWeight I a t (fun j => (w j : F)) i).coeff m)‖ ≤ max 1 A := by
  have he : markedTorusLinear I F a = characterLayer I 1 1 (1 : T → Fˣ) a 1 := by
    simpa using markedTorusLinear_layer (I := I) (F := F) a 1
  by_cases hn : m = 0
  · have hzero : (markedWeight I a t (fun j => (w j : F)) i).coeff 0 = (w i : F) := by
      change MvPolynomial.constantCoeff (markedWeight I a t (fun j => (w j : F)) i) = _
      rw [markedWeight, map_sub, MvPolynomial.constantCoeff_C]; split <;> simp only [markedTorusLinear, map_sum, map_mul, MvPolynomial.constantCoeff_X, mul_zero, Finset.sum_const_zero, map_zero, sub_zero]
    rw [hn, hzero, map_intCast, Complex.norm_intCast]
    exact (hw i).trans (le_max_right _ _)
  rw [markedWeight, coeff_sub, coeff_C, if_neg (Ne.symm hn), zero_sub, map_neg, norm_neg]
  split
  · rw [he]
    refine le_trans ?_ (ha.trans (le_max_right _ _))
    simpa using characterLayer_arch σ (N := 1) (j := 1) (by decide) le_rfl
      (1 : T → Fˣ) (by simp) a 1 m
  · simp <;> positivity

theorem gridWeightAbs [DecidableEq I] [DecidableEq T]
    (e : Fin d ≃ Letter (I ⊕ T)) (a : T → ℤ) (i : Fin d) :
    |(gridWeight e a i : ℝ)| ≤ ∑ r, |(a r : ℝ)| := by
  rw [gridWeight, Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  split <;> simp
end Q484.Mixed


