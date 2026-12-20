import Q484.SignedFull.RightPathReceive
import Q484.SignedFull.RightDigitReceive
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

theorem right_full_receive {K A : Type} [NormedField K] (σ : F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (x : MarkParam I J → K) {Ξ : Type} (letters : Ξ → Matrix X X (MvPolynomial V F))
    (raw : Ξ → Matrix X X F) (digits : Z → A → List Ξ)
    (w : Z → A → F) (c : Z → Matrix X X F) (S : Finset A)
    {B D δ : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ δ)
    (hw : ∀ t j, j ∈ S → ‖σ (w t j)‖ ≤ B)
    (hc : ∀ t i j, ‖σ (c t i j)‖ ≤ B * D^(p+1))
    {p : ℕ} (hD : 1 ≤ D) (hdigits : ∀ t a, a ∈ S → (digits t a).length ≤ p)
    (hop : ∀ z i j, localPair D δ (σ (raw z i j))
      (eval x (MvPolynomial.map σ (chartSubstitution row col scale u (letters z i j)))))
    (words : W → List Z) (out : Word I J r → Matrix Y X F) (input : Matrix X Y F) (α : F)
    {R : ℝ} {n : ℕ} (hBD : 1 ≤ B*D^(p+1)) (hα : ‖σ α‖ ≤ R)
    (hlen : ∀ w, (words w).length ≤ n)
    (ho : ∀ i j, ‖σ (directionEndpoint r out i j)‖ ≤ B*D^(p+1))
    (hi : ∀ i j, ‖σ (input i j)‖ ≤ B*D^(p+1))
    (l : W × Y) (k : Y) :
    let ops := fun t a => ((digits t a).map letters).prod
    let M := fun t a => ((digits t a).map raw).prod
    let poly := fun t => (∑ a ∈ S, (C (w t a) : MvPolynomial V F) • ops t a) +
      (c t).map (C : F →+* MvPolynomial V F)
    let actual := fun t => (∑ a ∈ S, w t a • M t a) + c t
    let shift := C α * sliceMatrix poly words ((directionEndpoint r out).map C) (input.map C) l k
    let T := fun b => C α * sliceMatrix (fun t => (poly t).map (chartSubstitution row col scale u))
      words ((out b).map C) (input.map C) l k
    chartWords r id (chartSubstitution row col scale u shift) T = T ∧
    localPair (R*(B*D^(p+1))^(n+2)) (R*((B*(δ*D^p))*(B*D^(p+1))^(n+1)))
      (σ (α * sliceMatrix actual words (directionEndpoint r out) input l k))
      (eval x (MvPolynomial.map σ (chartSubstitution row col scale u shift))) := by
  intro ops M poly actual shift T
  exact right_path_receive r row col scale u σ ultra x ops M w c S hB
    (mul_nonneg hd (pow_nonneg (zero_le_one.trans hD) p)) hw hc
    (fun t a ha => right_digit_receive row col scale u σ ultra x letters raw (digits t a)
      hD hd (hdigits t a ha) (fun z _ => hop z)) words out input α hBD hα hlen ho hi l k

end
end Q484.HeightGrid

