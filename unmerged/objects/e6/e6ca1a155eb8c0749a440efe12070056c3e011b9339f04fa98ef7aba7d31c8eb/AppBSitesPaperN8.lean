import Q484.Unnumbered.AppBSitesN7
import Q484.Unnumbered.AppBScaleInputN7
namespace Q484.Unnumbered
open Q484.Perimeter Q484.Spectral Q484.Tensor Real
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

theorem appBSitesPaperN8 {s : ℕ} {U : ℝ} (hs : 0 < s) (hu : 40 ≤ U)
    (hsU : (s : ℝ) ≤ U) {J : Type} [Fintype J]
    (support : J → Set (ChainSites s)) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hsupp : ∀ j, (support j).Nontrivial)
    (D : ChainSites s → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Z G : (∀ i, D i) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ)) (hq : 0 < q)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    (M : ℝ) (hM : 0 ≤ M)
    (bound : ∀ f, targetImages targets f →
      f.cost (ChainSites s) (chainPosition s U) D (fun i => (Z i : ℂ)) ≤ M) :
    let Y := originalIndicator support A D read
    let w := ∑ j, (log (Fintype.card (A j)) / log 2) * δ (chainPosition s U '' support j)
    ∀ K t γ : ℝ, 16*K ≤ U → 3 ≤ K → U^100 ≤ t →
      γ = (Real.sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2 →
      (log (Fintype.card (∀ i, D i)) / log 2) ≤ K * U^101 →
      ∀ tol denom : ℝ, frob (Y-Z-G) / frob Y ≤ tol →
      (b : ℝ) / ((b : ℝ) + (q : ℝ)) ≤ denom →
      ((3 / log 2) * tol + denom) * U^101 ≤ 1 →
      M ≤ w - t * γ / 2 + K * U → False := by
  intro Y w K t γ hk hK ht hg hd tol denom he hb budget hm
  have price := (appBScaleInputN7 (chainPosition s U) D Z targets ord ext M).mp bound
  refine appBSitesN7 hs hu hsU support A ha hsupp D read Z G b q hZ hG hq
    targets ord ext terminal M hM price K t γ hk hK ht hg hd ?_ hm
  have hf : 0 ≤ frob (Y-Z-G) / frob Y := div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have hl := Real.log_le_sub_one_of_pos
    (show 0 < 1 + 3 * (frob (Y-Z-G) / frob Y) by positivity)
  have hu0 : 0 ≤ U := by linarith
  apply le_trans _ budget
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hu0 101)
  apply add_le_add _ hb
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [hl,he]) (log_nonneg (by norm_num))

#print axioms appBSitesPaperN8
end Q484.Unnumbered
