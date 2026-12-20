import Q484.SignedFull.RightLetterReceive
import Q484.SignedFull.RightLetters
import Q484.SignedFull.RightReceive
import Q484.Tensor.SliceMatrix

namespace Q484.HeightGrid
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial
noncomputable section
variable {I J V X F Z W Y : Type} [Field F] [CharZero F] [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (r : ℕ)
    (row col : J → I) (scale : ℕ) (u : V → Option (MarkIndex I J))

theorem right_path_receive {K A : Type} [NormedField K] (σ : F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (x : MarkParam I J → K) (ops : Z → A → Matrix X X (MvPolynomial V F))
    (M : Z → A → Matrix X X F) (w : Z → A → F) (c : Z → Matrix X X F) (S : Finset A)
    {B D δ : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ δ)
    (hw : ∀ t j, j ∈ S → ‖σ (w t j)‖ ≤ B)
    (hc : ∀ t i j, ‖σ (c t i j)‖ ≤ B * D)
    (hop : ∀ t a, a ∈ S → ∀ i j, localPair D δ (σ (M t a i j))
      (eval x (MvPolynomial.map σ (chartSubstitution row col scale u (ops t a i j)))))
    (words : W → List Z) (out : Word I J r → Matrix Y X F) (input : Matrix X Y F) (α : F)
    {R : ℝ} {n : ℕ} (hBD : 1 ≤ B*D) (hα : ‖σ α‖ ≤ R)
    (hlen : ∀ w, (words w).length ≤ n)
    (ho : ∀ i j, ‖σ (directionEndpoint r out i j)‖ ≤ B*D)
    (hi : ∀ i j, ‖σ (input i j)‖ ≤ B*D)
    (l : W × Y) (k : Y) :
    let poly := fun t => (∑ a ∈ S, (C (w t a) : MvPolynomial V F) • ops t a) +
      (c t).map (C : F →+* MvPolynomial V F)
    let actual := fun t => (∑ a ∈ S, w t a • M t a) + c t
    let shift := C α * sliceMatrix poly words ((directionEndpoint r out).map C) (input.map C) l k
    let T := fun b => C α * sliceMatrix (fun t => (poly t).map (chartSubstitution row col scale u))
      words ((out b).map C) (input.map C) l k
    chartWords r id (chartSubstitution row col scale u shift) T = T ∧
    localPair (R*(B*D)^(n+2)) (R*((B*δ)*(B*D)^(n+1)))
      (σ (α * sliceMatrix actual words (directionEndpoint r out) input l k))
      (eval x (MvPolynomial.map σ (chartSubstitution row col scale u shift))) := by
  intro poly actual shift T
  exact ⟨right_slice_words r row col scale u poly words out input α l k,
    right_receive row col scale u σ ultra x poly actual words (directionEndpoint r out)
      input α hBD (mul_nonneg hB hd) hα hlen
      (right_letter_receive row col scale u σ ultra x ops M w c S hB hd hw hc hop) ho hi l k⟩

end
end Q484.HeightGrid

