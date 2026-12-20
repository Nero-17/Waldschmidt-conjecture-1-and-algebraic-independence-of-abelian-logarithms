import Q484.Unnumbered.AppBTreeInputN7
import Q484.Unnumbered.AppBScaleInputN7
namespace Q484.Unnumbered
open Q484.Perimeter Q484.Spectral Q484.Tensor Real
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

theorem appBRhoBoundN7 {U f : ℝ} {b q : ℕ}
    (hU : 2 ≤ U) (hf : 0 ≤ f) (hq : 0 < q)
    (hsmall : f * U^101 ≤ 1 / 12)
    (hscale : 4 * (b : ℝ) * U^101 ≤ (q : ℝ)) :
    (Real.log (1 + 3*f) / Real.log 2 +
      (b : ℝ) / ((b : ℝ) + (q : ℝ))) * U^101 ≤ 1 := by
  have hUp : 0 < U := by linarith
  have hpow : 0 ≤ U^101 := by positivity
  have hqp : 0 < (q : ℝ) := by exact_mod_cast hq
  have hbp : 0 ≤ (b : ℝ) := by positivity
  have hden : 0 < (b : ℝ) + (q : ℝ) := by positivity
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith
  have hlog2p : 0 < Real.log 2 := by linarith
  have hlog : Real.log (1 + 3*f) ≤ 3*f := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + 3*f by positivity)
    linarith
  have hfirst : Real.log (1 + 3*f) / Real.log 2 * U^101 ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hlog2p).mpr
    have h := mul_le_mul_of_nonneg_right hlog hpow
    linarith
  have hsecond : (b : ℝ) / ((b : ℝ) + (q : ℝ)) * U^101 ≤ 1 / 4 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).mpr
    linarith
  rw [add_mul]
  linarith

theorem appBUniformPriceN7 {S J : Type} [Fintype S] [Fintype J]
    (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hs : ∀ j, (support j).Nontrivial)
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Z G : (∀ i, D i) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ)) (hq : 0 < q)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    (M : ℝ) {V : Type} [Fintype V] (e : S ↪ V) (x : V → ℝ × ℝ)
    (coord : ∀ i, x (e i) = p i)
    (v : ℕ → V) (parent : ℕ → ℕ) (n : ℕ)
    (prior : ∀ k < n, parent k ≤ k)
    (fresh : ∀ k < n, ∀ i ≤ k, v i ≠ v (k+1))
    (cover : ∀ a, ∃ i ≤ n, v i = a)
    (hM : 0 ≤ M)
    (bound : ∀ f, targetImages targets f → f.cost S p D (fun i => (Z i : ℂ)) ≤ M) :
    let L := ∑ k ∈ Finset.range n, cartesianLength (x (v (parent k))) (x (v (k+1)))
    let Y := originalIndicator support A D read
    let w := ∑ j, (log (Fintype.card (A j)) / log 2) * δ (p '' support j)
    ∀ U K₁ K₂ K₃ gap : ℝ, 2 ≤ U → 0 ≤ K₁ → 0 ≤ K₂ → 0 ≤ K₃ → L ≤ K₁ →
      siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2) ≤ K₂ * U^101 →
      frob (Y-Z-G) / frob Y * U^101 ≤ 1 / 12 →
      4 * (b : ℝ) * U^101 ≤ (q : ℝ) →
      M ≤ w - gap + K₃ * U → (K₁ + K₂ + K₃) * 4 * U < gap → False := by
  intro L Y w U K₁ K₂ K₃ gap hu h₁ h₂ h₃ hl hd he hb hm hg
  have hU : 0 ≤ U := by linarith
  have hK : 0 ≤ K₁ + K₂ + K₃ := by positivity
  have price := (appBScaleInputN7 p D Z targets ord ext M).mp bound
  refine uniform_chain_tree_inputN7 p hp support A ha hs D read Z G b q hZ hG hq
    targets ord ext terminal M e x coord v parent n prior fresh cover hM price
    U (K₁ + K₂ + K₃) gap hu (hl.trans (by linarith)) ?_ ?_ ?_ ?_
  · exact hd.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hU 101))
  · exact appBRhoBoundN7 hu (div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) hq he hb
  · have hmul := mul_le_mul_of_nonneg_right (show K₃ ≤ K₁ + K₂ + K₃ by linarith) hU
    linarith only [hm, hmul]
  · apply lt_of_le_of_lt _ hg
    nlinarith only [mul_nonneg hK (show 0 ≤ U - 1 by linarith)]
#print axioms appBRhoBoundN7
#print axioms appBUniformPriceN7
end Q484.Unnumbered
