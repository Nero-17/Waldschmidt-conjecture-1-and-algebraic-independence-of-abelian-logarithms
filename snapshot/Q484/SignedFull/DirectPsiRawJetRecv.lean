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
  have h := Q484.Mixed.markedWordReceive q σ W f x n b e H G B hH hG hB hf he hc hw hx i (n := n)
  have ha : ‖σ (algebraicJet (fun l p => ∑ j, W l j * pderiv j p) (eval x) (f i) k)‖ ≤
      Real.exp (H + b*B + n*(G + e*B + Real.log q)) := by
    unfold algebraicJet wordCoefficient
    rw [map_sum]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro a _
    split
    · simp only [div_eq_inv_mul]
      exact h a le_rfl
    · rw [map_zero,norm_zero]; positivity
  refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, mul_neg]
  unfold n
  rw [add_neg_cancel_right]

#print axioms psiRawJetRecv

variable [NumberField F] {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [hp : Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]

theorem directPsiRawJetRecv (p : S → MvPolynomial V F)
    (W : Fin d → U → MvPolynomial U F) (f : V → MvPolynomial U F) (x : I → U → F)
    (bad : FinitePlace F → Finset I) {bits D J b e : ℕ} {H G B recvHeight : ℝ}
    (hH : 0 ≤ H) (hG : 0 ≤ G) (hB : 0 ≤ B)
    (hp₀ : ∀ u m, IdealClears (Ideal.span {((2:𝓞 F)^bits)}) ((p u).coeff m))
    (hdeg : ∀ u, (p u).totalDegree ≤ D)
    (hf : ∀ i, (f i).totalDegree ≤ b) (he : ∀ i j, (W i j).totalDegree ≤ e)
    (hr : ∀ (v : ↥(receivingPlaces F place)) y, y ∉ bad v.val →
      let σ := algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
      (∀ i m, ‖σ ((f i).coeff m)‖ ≤ Real.exp H) ∧
      (∀ i j m, ‖σ ((W i j).coeff m)‖ ≤ Real.exp G) ∧
      (∀ i, ‖σ (x y i)‖ ≤ Real.exp B))
    (hcost : (2:ℝ)^bits * Real.exp (H + b*B)^D /
        Real.exp (-(G + e*B + Real.log q))^J ≤ (2:ℝ)^recvHeight) :
    ∀ (v : ↥(receivingPlaces F place)) u y, y ∉ bad v.val → ∀ k, (∑ j, k j) ≤ J →
      ‖algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
        (letterCoeff (p u) (fun i => algebraicJet (fun l r => ∑ j, W l j * pderiv j r)
          (eval (x y)) (f i)) k)‖ ≤ (2:ℝ)^recvHeight := by
  have hq := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast hp.out.one_le)
  refine directPsiRawRecv q place p _ bad (Real.exp_pos _) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (by positivity))) (Real.one_le_exp_iff.mpr (by positivity)) hp₀ hdeg ?_ hcost
  intro v y hy
  obtain ⟨hc, hw, hx⟩ := hr v y hy
  exact psiRawJetRecv q _ W f (x y) b e H G B hH hG hB hf he hc hw hx

#print axioms directPsiRawJetRecv
end Q484.Signed.Direct
