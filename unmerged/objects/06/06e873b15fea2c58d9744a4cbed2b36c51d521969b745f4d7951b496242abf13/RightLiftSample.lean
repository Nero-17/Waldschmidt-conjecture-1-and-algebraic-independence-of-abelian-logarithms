import Q484.SignedFull.PricedSignedSite
import Q484.SignedFull.RightLiftSite
namespace Q484.HeightGrid
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial
open Q484.Smooth Q484.Spectral Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {I J V X F W Y : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (r : ℕ)
    (row col : J → I) (scale : ℕ) (idx : V → Option (MarkIndex I J))
    {m s : ℕ} {Ξ : Type}

theorem right_lift_sample {K : Type} [NormedField K] (σ : F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (x : MarkParam I J → K) (letters : Ξ → Matrix X X (MvPolynomial V F))
    (corr : Matrix X X F) (lift : Ξ → Matrix X X F) (Dstar : Ξ → Matrix X X K)
    (actual : Ξ → Matrix X X F) (digits : Fin (m*s) × Bool → ℤ → List Ξ)
    (u : Fin (m*s) × Bool → ℕ → ℤ) (w : Fin (m*s) × Bool → ℕ → F)
    (c : Fin (m*s) × Bool → Matrix X X F) (S : Finset ℕ)
    {p : ℕ} {B D δ ε : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ δ)
    (hw : ∀ t j, j ∈ S → ‖σ (w t j)‖ ≤ B)
    (hc : ∀ t i j, ‖σ (c t i j)‖ ≤ B * D^(p+1))
    (hD : 1 ≤ D) (hl : ∀ t z, (digits t z).length ≤ p)
    (hdD : δ ≤ D) (heD : ε ≤ D) (hL : ∀ z i j, ‖σ (actual z i j)‖ ≤ D)
    (words : W → List (Fin (m*s) × Bool)) (out : Word I J r → Matrix Y X F) (input : Matrix X Y F) (α : F)
    {R : ℝ} {n : ℕ} (hBD : 1 ≤ B*D^(p+1)) (hα : ‖σ α‖ ≤ R)
    (hlen : ∀ w, (words w).length ≤ n)
    (ho : ∀ i j, ‖σ (directionEndpoint r out i j)‖ ≤ B*D^(p+1))
    (hi : ∀ i j, ‖σ (input i j)‖ ≤ B*D^(p+1))
    (l : W × Y) (k : Y) :
    let Dp := fun z => (letters z).map (fun p => eval x (MvPolynomial.map σ (chartSubstitution row col scale idx p)))
    let E := fun z => (actual z).map σ - Dstar z + Dp z * (1 - corr.map σ)
    (∀ z i j, ‖Dstar z i j - Dp z i j‖ ≤ δ) →
    (∀ z i j, ‖E z i j - σ (lift z i j)‖ ≤ ε) →
    let raw : Ξ → Matrix X X (MvPolynomial V F) := fun z =>
      letters z * corr.map (C : F →+* MvPolynomial V F) + (lift z).map C
    let base := entryBasis (Ξ := Ξ) (X := X) (F := F)
    let coeff := fun a (b : X × X) => raw a b.1 b.2
    let coef := fun a b => chartSubstitution row col scale idx (coeff a b)
    let rawOp := sampledOps (weightedLetters base coeff Finset.univ) digits u
    let op := sampledOps (weightedLetters base coef Finset.univ) digits u
    let poly := fun t => (∑ j ∈ S, (C (w t j) : MvPolynomial V F) • rawOp t j) + (c t).map C
    let model := fun t => (∑ j ∈ S, (C (w t j) : MvPolynomial (MarkParam I J) F) • op t j) + (c t).map C
    let M := fun t => (∑ j ∈ S, w t j • ((digits t (u t j)).map actual).prod) + c t
    let shift := C α * sliceMatrix poly words ((directionEndpoint r out).map C) (input.map C) l k
    let T := fun b => C α * sliceMatrix model words ((out b).map C) (input.map C) l k
    chartWords r id (chartSubstitution row col scale idx shift) T = T ∧
    localPair (R*(B*D^(p+1))^(n+2)) (R*((B*(max δ ε*D^p))*(B*D^(p+1))^(n+1)))
      (σ (α * sliceMatrix M words (directionEndpoint r out) input l k))
      (eval x (MvPolynomial.map σ (chartSubstitution row col scale idx shift))) := by
  intro Dp E hDstar hLift raw
  exact right_sample_site r row col scale idx σ ultra x raw actual digits u w c S hB
    (hd.trans (le_max_left _ _)) hw hc hD hl
    (right_lift_site row col scale idx σ ultra x letters actual Dstar corr lift hdD heD hL hDstar hLift)
    words out input α hBD hα hlen ho hi l k

#print axioms right_lift_sample
end Q484.HeightGrid

