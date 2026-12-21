import JActualAppNonexpansive
import Q484.Spectral.PatternEntropyThree

namespace Q484.Spectral
open Q484.Unnumbered20 Real Q484.Tensor Q484.OneEquation Q484.Perimeter
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

theorem actualChainObstruction29 (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25)
    {S J T : Type} [Fintype S] [Nontrivial S] [Fintype J] [Fintype T]
    (support : J → Set S) (B : J → Type) [∀ j, Fintype (B j)]
    (hb : ∀ j, 0 < Fintype.card (B j)) (hs : ∀ j, (support j).Nonempty)
    (D : S → Type) [∀ j, Fintype (D j)]
    (read : ∀ j, D j ≃ (∀ k, j ∈ support k → B k))
    (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (inc : S ↪ T) (y : T → ℝ × ℝ) (hy : ∀ j, y (inc j) = p j)
    (Z G : (∀ j, D j) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ))
    (M err t γ : ℝ) (hq : 0 < q) (hM : 0 ≤ M)
    (hγ : γ ∈ Set.Icc (0 : ℝ) (1/2))
    (tree : TreeSpan y Set.univ (1+2*γ))
    (main : geodesicCostBound p D (fun z => (Z z : ℂ)) M) :
    let Y := originalIndicator support B D read
    let ρ := log (1+3*(frob (Y-Z-G) / frob Y)) / log 2 + (b : ℝ) / (b + (q : ℝ))
    let w := ∑ j, (log (Fintype.card (B j)) / log 2) * Q484.Tensor.δ (p '' support j)
    let A := siteDiameter p * (log (Fintype.card (∀ j, D j)) / log 2)
    ρ ≤ 2/3 → ρ*A ≤ 1 → M ≤ w-t*γ/2+err → t*γ/2-err ≤ 5 := by
  intro Y ρ w A hρ hA hmain
  have hL : 0 ≤ 1+2*γ := by linarith [hγ.1]
  have hupper : w ≤ M + ρ*A + (1+2*γ)*patternEntropy ρ :=
    actualNonexpansive29 extension comparison boundary support B hb hs D read p hp inc y hy
      Z G b q hZ hG M (1+2*γ) hq hM hL tree main hρ
  have hlog : log 3 / log 2 ≤ 2 := by
    apply (div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr
    have h := log_le_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ 2*2)
    rw [Real.log_mul (by norm_num) (by norm_num)] at h
    linarith
  have hn : 0 ≤ ρ := by
    unfold ρ
    refine add_nonneg (div_nonneg (log_nonneg ?_) (by positivity)) (by positivity)
    apply le_add_of_nonneg_right
    unfold frob
    positivity
  have he := (patternEntropy_le_log_three ρ ⟨hn,by linarith [hρ]⟩).trans hlog
  have hent := mul_le_mul_of_nonneg_left he hL
  linarith only [hupper,hmain,hA,hent,hγ.2]

#print axioms actualChainObstruction29
end Q484.Spectral
