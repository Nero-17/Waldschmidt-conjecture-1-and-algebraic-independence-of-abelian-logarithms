import Q484.SignedFull.DirectPsiRawRecv
import Q484.HeightFull.MarkedWordReceive
import Q484.Readout.WordDenominator

namespace Q484.Signed.Direct
open Q484.Local Q484.Readout Q484.Smooth Q484.AddChange Q484.Division
open NumberField IsDedekindDomain MvPolynomial
open scoped NumberField Classical
set_option maxHeartbeats 2500000

variable {F I S V U : Type} [Field F] [Fintype U] {d : ℕ}

theorem psiRawJetRecv {L : Type} [NormedField L] [IsUltrametricDist L]
    (q : ℕ) [Fact q.Prime] [NormedAlgebra ℚ_[q] L] (σ : F →+* L)
    (W : Fin d → U → MvPolynomial U F) (f : V → MvPolynomial U F) (x : U → F)
    (b e : ℕ) (H G B : ℝ) (hH : 0 ≤ H) (hG : 0 ≤ G) (hB : 0 ≤ B)
    (hf : ∀ i, (f i).totalDegree ≤ b) (he : ∀ i j, (W i j).totalDegree ≤ e)
    (hc : ∀ i m, ‖σ ((f i).coeff m)‖ ≤ Real.exp H)
    (hw : ∀ i j m, ‖σ ((W i j).coeff m)‖ ≤ Real.exp G)
    (hx : ∀ i, ‖σ (x i)‖ ≤ Real.exp B) (i : V) (k : Fin d → ℕ) :
    ‖σ (algebraicJet (fun l p => ∑ j, W l j * pderiv j p) (eval x) (f i) k)‖ *
      Real.exp (-(G + e*B + Real.log q))^(∑ j, k j) ≤ Real.exp (H + b*B) := by
  let n := ∑ j, k j
  have h := Q484.Mixed.markedWordReceive q σ W f x n b e H G B hH hG hB hf he hc hw hx i
  have ha : ‖σ (algebraicJet (fun l p => ∑ j, W l j * pderiv j p) (eval x) (f i) k)‖ ≤
      Real.exp (H + b*B + n*(G + e*B + Real.log q)) := by
    unfold algebraicJet wordCoefficient
    rw [map_sum]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro a _
    split
    · rw [div_eq_inv_mul]
      exact h a le_rfl
    · rw [map_zero,norm_zero]; positivity
  refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, mul_neg, add_neg_cancel_right]

#print axioms psiRawJetRecv
end Q484.Signed.Direct
