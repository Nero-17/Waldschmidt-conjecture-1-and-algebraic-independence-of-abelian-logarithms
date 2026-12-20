import Q484.SignedFull.RightLetters
import Q484.Tensor.SlicePair
import Q484.Tensor.SliceMatrix

namespace Q484.HeightGrid
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial
noncomputable section
variable {I J V X F Z W Y : Type} [Field F] [CharZero F] [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (r : ℕ)
    (row col : J → I) (scale : ℕ) (u : V → Option (MarkIndex I J))

theorem right_letter_receive {K A : Type} [NormedField K] (σ : F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (x : MarkParam I J → K) (ops : Z → A → Matrix X X (MvPolynomial V F))
    (M : Z → A → Matrix X X F) (w : Z → A → F) (c : Z → Matrix X X F) (S : Finset A)
    {B D δ : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ δ)
    (hw : ∀ t j, j ∈ S → ‖σ (w t j)‖ ≤ B)
    (hc : ∀ t i j, ‖σ (c t i j)‖ ≤ B * D)
    (hop : ∀ t a, a ∈ S → ∀ i j, localPair D δ (σ (M t a i j))
      (eval x (MvPolynomial.map σ (chartSubstitution row col scale u (ops t a i j)))))
    (t : Z) (i j : X) :
    localPair (B*D) (B*δ) (σ (((∑ a ∈ S, w t a • M t a) + c t) i j))
      (eval x (MvPolynomial.map σ (chartSubstitution row col scale u
        (((∑ a ∈ S, (C (w t a) : MvPolynomial V F) • ops t a) + (c t).map (C : F →+* MvPolynomial V F)) i j)))) := by
  have e := congrArg (fun N : Matrix X X (MvPolynomial (MarkParam I J) F) => N i j)
    (chart_weighted_ops row col scale u ops w c S t)
  rw [Matrix.map_apply] at e
  rw [e]
  have h := stationSum ultra S (fun a => σ (w t a)) (fun a => σ (M t a i j))
    (fun a => MvPolynomial.map σ (chartSubstitution row col scale u (ops t a i j)))
    (σ (c t i j)) x hB hd (hw t) (hc t i j) (fun a ha => hop t a ha i j)
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, map_add, map_sum, map_mul, MvPolynomial.map_C, eval_C] at h ⊢
  rw [add_comm, add_comm _ (σ (c t i j))]
  exact h

end
end Q484.HeightGrid

