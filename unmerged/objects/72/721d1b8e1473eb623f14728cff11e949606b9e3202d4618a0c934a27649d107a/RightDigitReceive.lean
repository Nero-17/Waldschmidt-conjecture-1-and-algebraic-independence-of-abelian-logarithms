import Q484.Upper.PolyWordEval
import Q484.SignedFull.RightSlice
import Q484.Tensor.SlicePair
import Q484.Tensor.SliceMatrix

namespace Q484.HeightGrid
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial
noncomputable section
variable {I J V X F Z W Y : Type} [Field F] [CharZero F] [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (r : ℕ)
    (row col : J → I) (scale : ℕ) (u : V → Option (MarkIndex I J))

theorem right_digit_receive {K : Type} [NormedField K] (σ : F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (x : MarkParam I J → K) (ops : Z → Matrix X X (MvPolynomial V F))
    (A : Z → Matrix X X F) (L : List Z)
    {B δ : ℝ} {n : ℕ} (hB : 1 ≤ B) (hd : 0 ≤ δ) (hlen : L.length ≤ n)
    (hop : ∀ z ∈ L, ∀ i j, localPair B δ (σ (A z i j))
      (eval x (MvPolynomial.map σ (chartSubstitution row col scale u (ops z i j)))))
    (i j : X) :
    localPair (B^(n+1)) (δ*B^n) (σ ((L.map A).prod i j))
      (eval x (MvPolynomial.map σ (chartSubstitution row col scale u ((L.map ops).prod i j)))) := by
  let φ : MvPolynomial V F →+* MvPolynomial (MarkParam I J) K :=
    (MvPolynomial.map σ).comp (aeval (chartArgument row col scale
      (MvPolynomial.X : MarkParam I J → MvPolynomial (MarkParam I J) F) ∘ u)).toRingHom
  have hl : List.Forall₂ (fun (M : Matrix X X K) (P : Matrix X X (MvPolynomial (MarkParam I J) K)) =>
      ∀ i j, localPair B δ (M i j) (eval x (P i j)))
      (L.map fun z => (A z).map σ) (L.map fun z => (ops z).map φ) := by
    clear hlen
    induction L with
    | nil => exact .nil
    | cons z L ih => exact .cons (hop z (by simp)) (ih (fun a ha => hop a (List.mem_cons_of_mem _ ha)))
  have h := localPathBounds ultra _ (1 : Matrix X X (MvPolynomial (MarkParam I J) K))
    _ (1 : Matrix X X K) x (zero_le_one.trans hB) hd hl (fun a b => by
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab, localPair, hB, hd, zero_le_one.trans hB]) i j
  rw [Matrix.mul_one, Matrix.mul_one, List.length_map] at h
  change localPair _ _ ((L.map A).prod.map σ i j) (eval x ((L.map ops).prod.map φ i j))
  rw [Q484.Upper.polyWordMap, Q484.Upper.polyWordMap]
  have hp := pow_le_pow_right₀ hB (Nat.succ_le_succ hlen)
  exact ⟨h.1.trans hp,h.2.1.trans hp,h.2.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hB hlen) hd)⟩

end
end Q484.HeightGrid

