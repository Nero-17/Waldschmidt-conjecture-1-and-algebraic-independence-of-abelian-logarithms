import Q484.Perimeter.Uniform
import Q484.Spectral.PatternEntropyThree

namespace Q484.Unnumbered
open Q484.Perimeter Q484.Spectral Q484.Tensor Real
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- Appendix B, application to the chains. K simultaneously bounds the tree
length, the scaled entry cost and the coefficient of the linear overhead. -/
theorem uniform_chain_contradiction {S J : Type} [Fintype S] [Fintype J]
    (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hs : ∀ j, (support j).Nontrivial)
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Z G : (∀ i, D i) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ)) (hq : 0 < q)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    (M L : ℝ) (tree : TreeSpan p Set.univ L) (hM : 0 ≤ M)
    (bound : ∀ T ∈ targets, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      a * T.cost S y D (fun i => (Z i : ℂ)) ≤ M) :
    let Y := originalIndicator support A D read
    let ρ := log (1+3*(frob (Y-Z-G) / frob Y)) / log 2 + (b : ℝ) / (b + (q : ℝ))
        let w := ∑ j, (log (Fintype.card (A j)) / log 2) * δ (p '' support j)
    ∀ U K gap : ℝ, 2 ≤ U → L ≤ K →
      siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2) ≤ K * U^101 →
      ρ * U^101 ≤ 1 → M ≤ w - gap + K * U → K * U + 3*K < gap → False := by
  intro Y ρ w U K gap hu hl hd he hm hg
  have hk : 0 ≤ K := tree.nonneg.trans hl
  have hr : 0 ≤ ρ := by
    have hf : 0 ≤ frob (Y-Z-G) / frob Y := div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
    exact add_nonneg (div_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity)))
      (log_nonneg (by norm_num))) (by positivity)
  have hpow : 2 ≤ U^101 := hu.trans (le_self_pow₀ (by linarith : 1 ≤ U) (by decide))
  have ht : ρ ≤ 2/3 := by linarith only [mul_le_mul_of_nonneg_left hpow hr, he]
  have hgrid := uniform_network p hp support A ha hs D read Z G b q hZ hG hq
    targets ord ext terminal M L tree hM bound ht
  change w ≤ M + ρ * _ + L * patternEntropy ρ at hgrid
  have hd' := (mul_le_mul_of_nonneg_left hd hr).trans
    (show ρ * (K * U^101) ≤ K by nlinarith only [mul_le_mul_of_nonneg_left he hk])
  have hlog : log 3 / log 2 ≤ 2 := by
    rw [div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
    have h := log_le_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ 2^2)
    rw [log_pow] at h
    norm_num at h
    exact h
  have hh := mul_le_mul_of_nonneg_left
    ((patternEntropy_le_log_three ρ ⟨hr, by linarith⟩).trans hlog) tree.nonneg
  linarith only [hgrid, hd', hh, hl, hm, hg]

end Q484.Unnumbered

#print axioms Q484.Unnumbered.uniform_chain_contradiction
