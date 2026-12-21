import Q484.Unnumbered.AppBSitesPaperN8
import Q484.Unnumbered20.ScaledBudget

namespace Q484.Unnumbered
open Q484.Perimeter Q484.Spectral Q484.Tensor Q484.Scales Real Filter
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

theorem appBEventualSitesN8 {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (K : ℝ) (hK : 3 ≤ K) :
    ∀ᶠ i in atTop,
      let U := (auxU k (m i) : ℝ)
      ∀ {s : ℕ}, 0 < s → (s : ℝ) ≤ U →
      ∀ {J : Type} [Fintype J] (support : J → Set (ChainSites s))
        (A : J → Type) [∀ j, Fintype (A j)],
      (∀ j, 0 < Fintype.card (A j)) → (∀ j, (support j).Nontrivial) →
      ∀ (B : ChainSites s → Type) [∀ r, Fintype (B r)]
        (read : ∀ r, B r ≃ (∀ j, r ∈ support j → A j))
        (Z G : (∀ r, B r) → ℝ) (b q : ℕ),
      (∀ z, ∃ c : ℤ, Z z = (c : ℝ) / 2 ^ b) →
      (∀ z, ∃ c : ℤ, G z = 2 ^ q * (c : ℝ)) → 0 < q →
      ∀ targets : Set ImageTarget, (∀ T ∈ targets, T.ordinary) →
      (∀ T ∈ targets, T.kirszbraun) → fixedTerminalFlux targets →
      ∀ M : ℝ, 0 ≤ M →
      (∀ f, targetImages targets f →
        f.cost (ChainSites s) (chainPosition s U) B (fun r => (Z r : ℂ)) ≤ M) →
      let Y := originalIndicator support A B read
      let w := ∑ j, (log (Fintype.card (A j)) / log 2) * δ (chainPosition s U '' support j)
      ∀ t γ : ℝ, U^100 ≤ t →
      γ = (Real.sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2 →
      log (Fintype.card (∀ r, B r)) / log 2 ≤ K * U^101 →
      frob (Y-Z-G) / frob Y ≤ (2 : ℝ)^(-(U^350)) →
      (b : ℝ) / ((b : ℝ) + (q : ℝ)) ≤ ((D i : ℝ)^(a/2))⁻¹ →
      M ≤ w - t * γ / 2 + K * U → False := by
  have top : Tendsto (fun i => (auxU k (m i) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((U_top hk).comp h.m_top)
  filter_upwards [Q484.Unnumbered20.scaled_budget h hk ha,
    top.eventually (eventually_ge_atTop 40),
    top.eventually (eventually_ge_atTop (16*K))] with i budget hu hku
  intro U s hs hsU J instJ support A instA hA hsupp B instB read Z G b q hZ hG hq
    targets ord ext terminal M hM bound Y w t γ ht hg hd he hb hm
  exact appBSitesPaperN8 hs hu hsU support A hA hsupp B read Z G b q hZ hG hq
    targets ord ext terminal M hM bound K t γ hku hK ht hg hd
    ((2 : ℝ)^(-(U^350))) (((D i : ℝ)^(a/2))⁻¹) he hb budget hm

#print axioms appBEventualSitesN8
end Q484.Unnumbered
