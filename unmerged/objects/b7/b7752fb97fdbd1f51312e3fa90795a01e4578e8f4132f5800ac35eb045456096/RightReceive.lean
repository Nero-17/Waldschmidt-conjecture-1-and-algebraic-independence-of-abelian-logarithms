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

theorem right_receive {K : Type} [NormedField K] (σ : F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (x : MarkParam I J → K) (ops : Z → Matrix X X (MvPolynomial V F))
    (A : Z → Matrix X X F) (words : W → List Z)
    (out : Matrix Y X F) (input : Matrix X Y F) (c : F)
    {B δ R : ℝ} {n : ℕ} (hB : 1 ≤ B) (hd : 0 ≤ δ) (hc : ‖σ c‖ ≤ R)
    (hlen : ∀ w, (words w).length ≤ n)
    (hop : ∀ z i j, localPair B δ (σ (A z i j))
      (eval x (MvPolynomial.map σ (chartSubstitution row col scale u (ops z i j)))))
    (ho : ∀ i j, ‖σ (out i j)‖ ≤ B) (hi : ∀ i j, ‖σ (input i j)‖ ≤ B)
    (l : W × Y) (k : Y) :
    localPair (R*B^(n+2)) (R*(δ*B^(n+1))) (σ (c * sliceMatrix A words out input l k))
      (eval x (MvPolynomial.map σ (chartSubstitution row col scale u
        (C c * sliceMatrix ops words (out.map C) (input.map C) l k)))) := by
  let poly := fun z => (ops z).map (chartSubstitution row col scale u)
  have hmap : (sliceMatrix poly words (out.map C) (input.map C)).map (MvPolynomial.map σ) =
      sliceMatrix (fun z => (poly z).map (MvPolynomial.map σ)) words
        ((out.map σ).map C) ((input.map σ).map C) := by
    rw [sliceMatrix_map]
    congr 1 <;> ext i j : 1 <;> simp
  rw [chart_slice row col scale u ops words out input, map_mul, map_mul, MvPolynomial.map_C,
    map_mul, eval_C]
  change localPair _ _ (σ c * (sliceMatrix A words out input).map σ l k)
    (σ c * eval x ((sliceMatrix poly words (out.map C) (input.map C)).map (MvPolynomial.map σ) l k))
  rw [sliceMatrix_map, hmap]
  have h := slicePair ultra (fun z => (A z).map σ) (fun z => (poly z).map (MvPolynomial.map σ))
    words (out.map σ) (input.map σ) x hB hd hlen hop ho hi l k
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul]; exact mul_le_mul hc h.1 (norm_nonneg _) ((norm_nonneg _).trans hc)
  · rw [norm_mul]; exact mul_le_mul hc h.2.1 (norm_nonneg _) ((norm_nonneg _).trans hc)
  · rw [← mul_sub, norm_mul]; exact mul_le_mul hc h.2.2 (norm_nonneg _) ((norm_nonneg _).trans hc)

end
end Q484.HeightGrid

