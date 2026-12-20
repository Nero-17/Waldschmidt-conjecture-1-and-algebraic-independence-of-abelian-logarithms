import Q484.Smooth.SliceDimension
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

open Q484.Smooth in
theorem appBPhysicalCardN8 {H m N s U : ℕ} [Nonempty (sliceData H m N s)]
    (hsize : H * N^m ≤ 2^(U/2)) {K : ℝ} (hk : 3 ≤ K) :
    log (Fintype.card (ChainEntries (m*s) (Fintype.card (sliceData H m N s)) (U^100))) /
      log 2 ≤ K * (U : ℝ)^101 := by
  let d := Fintype.card (sliceData H m N s)
  have hd : 0 < d := Fintype.card_pos
  have hj : 2^(m*s) * d ≤ 2^U := by
    refine le_trans ?_ (hsize.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self U 2)))
    simp only [d, sliceData, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [Nat.mul_comm m s, pow_mul, mul_left_comm, ← mul_pow]
    exact Nat.mul_le_mul_left H (Nat.pow_le_pow_left (Nat.mul_div_le N (2^s)) m)
  have hbase : (2^(m*s))^3 * d^2 ≤ (2^U)^3 := by
    refine le_trans ?_ (Nat.pow_le_pow_left hj 3)
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd (by decide : 2 ≤ 3))
  rw [chainEntries_card]
  change log ((((2^(m*s))^3 * d^2)^(U^100) : ℕ) : ℝ) / log 2 ≤ _
  have hb := Nat.pow_le_pow_left hbase (U^100)
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  refine (Real.log_le_log (by positivity) (Nat.cast_le.mpr hb)).trans ?_
  push_cast
  rw [Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast
  calc
    _ = 3 * (U:ℝ)^101 * log 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (by positivity))
      (Real.log_nonneg (by norm_num))

#print axioms appBPhysicalCardN8
#print axioms appBCardBudgetN8
#print axioms appBSitesCardN8
end Q484.Unnumbered

