import Q484.SingleCrystal.StreamArchSlice
import Q484.HeightFull.ChosenSignedFixedWordMass
import Q484.HeightGrid.OrbitPolynomial
import Q484.Smooth.WordDen
import Q484.Tensor.HeightWhole
namespace Q484.SingleCrystal
open Q484.General Q484.HeightGrid Q484.Tensor Q484.Smooth Q484.Compression
open Q484.Spectral Q484.Criterion Q484.Readout MvPolynomial
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

theorem streamArchOpBound {F X V Z : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
    [Fintype V] {H rows N len bits U M T rank p d n : ℕ}
    (P : Z → Matrix X X (MvPolynomial V F)) (y : ℝ)
    (digits : Fin (rows*len) × Bool → ℤ → List Z)
    (shift : Fin (rows*len) × Bool → ℕ → ℤ)
    {weight : Fin (rows*len) × Bool → ℕ → F} {corr : Fin (rows*len) × Bool → Matrix X X F}
    {out : Matrix (sliceEndpoint H rows N len) X F}
    {input : Matrix X (sliceEndpoint H rows N len) F}
    {mass : ℝ} (hm : 0 ≤ mass)
    (hp : ∀ l i j, (P l i j).totalDegree ≤ d ∧ ∀ τ : F →ₐ[ℚ] ℂ,
      ∑ e ∈ (P l i j).support, ‖τ ((P l i j).coeff e)‖ ≤ mass)
    (hd : ∀ r j, j ∈ waveIndices y → (digits r (shift r j)).length ≤ p)
    (hh : WholeHeight bits U M T rank weight corr out input) (node : V → Fin n) (τ : F →ₐ[ℚ] ℂ) :
    let B := (1 + (Fintype.card X:ℝ)*mass)^p * (max 1 (n:ℝ))^(p*d)
    let term := sliceMatrix (rawPoly P (fun r j => digits r (shift r j)) weight corr (waveIndices y))
      word (out.map C) (input.map C)
    ‖(fun ab : (sliceWords rows len × sliceEndpoint H rows N len) × sliceEndpoint H rows N len =>
        τ (eval (fun a => ((node a).val : F)) (term ab.1 ab.2)))‖ + 1 ≤
      (Fintype.card X:ℝ)^(rows*len+1) * (2^M + 2 / (2:ℝ)^bits)^2 *
        (((waveIndices y).card:ℝ) * ((1 + 2 / (2:ℝ)^bits) * B) +
         (rank:ℝ) * (1 + 2 / (2:ℝ)^bits) * (2^(2*U+2*M+T+1) + 2 / (2:ℝ)^bits))^(rows*len) + 1 := by
  intro B term
  refine (streamArchSlice P y digits shift hm hp hd hh node τ).trans ?_
  dsimp only
  have hge : 1 ≤ (max 1 (n:ℝ))^d := one_le_pow₀ (le_max_left _ _)
  have hle : (1 + (Fintype.card X:ℝ)*(mass*(max (n:ℝ) 1)^d))^p ≤ B := by
    unfold B
    rw [Nat.mul_comm p d,pow_mul,← mul_pow,max_comm (n:ℝ) 1]
    exact pow_le_pow_left₀ (by positivity) (by linarith) p
  have hpos : 0 ≤ B := by unfold B; positivity
  gcongr
#print axioms streamArchOpBound
end Q484.SingleCrystal
