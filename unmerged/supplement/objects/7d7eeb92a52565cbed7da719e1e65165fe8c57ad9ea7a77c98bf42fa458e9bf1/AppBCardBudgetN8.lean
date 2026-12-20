import Q484.Unnumbered.AppBSitesN7
import Q484.Spectral.Sites
namespace Q484.Unnumbered
open Q484.Perimeter Q484.Spectral Q484.Tensor Real
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

theorem appBCardBudgetN8 {s d n : ℕ} {U K C R : ℝ}
    (hs : (s : ℝ) ≤ U) (hd : 0 < d)
    (hn : (n : ℝ) ≤ C * U^100) (hr : log d / log 2 ≤ R * U)
    (hk : C * (3 + 2 * R) ≤ K) :
    log (Fintype.card (ChainEntries s d n)) / log 2 ≤ K * U^101 := by
  have hu : 0 ≤ U := le_trans (by positivity) hs
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have h0 : 0 ≤ log d / log 2 := div_nonneg (Real.log_nonneg hd') h2.le
  calc
    _ = (n : ℝ) * (3 * s + 2 * (log d / log 2)) := by
      rw [chainEntries_card]
      push_cast
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      field_simp
      <;> ring
    _ ≤ (C * U^100) * (3 * U + 2 * (R * U)) :=
      mul_le_mul hn (by linarith) (by positivity) ((Nat.cast_nonneg n).trans hn)
    _ = C * (3 + 2 * R) * U^101 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hk (by positivity)

theorem appBSitesCardN8 {s : ℕ} {U : ℝ} (hs : 0 < s) (hu : 40 ≤ U)
    (hsU : (s : ℝ) ≤ U) {J : Type} [Fintype J]
    (support : J → Set (ChainSites s)) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hsupp : ∀ j, (support j).Nontrivial)
    (D : ChainSites s → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    {d n : ℕ} (equiv : (∀ i, D i) ≃ ChainEntries s d n) (hd : 0 < d)
    {C R : ℝ} (hn : (n : ℝ) ≤ C * U^100) (hr : log d / log 2 ≤ R * U)
    (Z G : (∀ i, D i) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ)) (hq : 0 < q)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    (M : ℝ) (hM : 0 ≤ M)
    (bound : ∀ T ∈ targets, ∀ a : ℝ, 0 < a → ∀ y : ChainSites s → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (chainPosition s U i) (chainPosition s U j)) →
      a * T.cost (ChainSites s) y D (fun i => (Z i : ℂ)) ≤ M) :
    let Y := originalIndicator support A D read
    let ρ := log (1+3*(frob (Y-Z-G) / frob Y)) / log 2 + (b : ℝ) / (b + (q : ℝ))
        let w := ∑ j, (log (Fintype.card (A j)) / log 2) * δ (chainPosition s U '' support j)
    ∀ K t γ : ℝ, 16*K ≤ U → 3 ≤ K → U^100 ≤ t →
      γ = (Real.sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2 →
      C * (3 + 2 * R) ≤ K →
      ρ * U^101 ≤ 1 → M ≤ w - t * γ / 2 + K * U → False := by
  intro Y ρ w K t γ hk hK ht hg hsize he hm
  refine appBSitesN7 hs hu hsU support A ha hsupp D read Z G b q hZ hG hq
    targets ord ext terminal M hM bound K t γ hk hK ht hg ?_ he hm
  rw [Fintype.card_congr equiv]
  exact appBCardBudgetN8 hsU hd hn hr hsize

#print axioms appBCardBudgetN8
#print axioms appBSitesCardN8
end Q484.Unnumbered
