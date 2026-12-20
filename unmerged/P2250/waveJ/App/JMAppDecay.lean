import JLAppDecay

open Filter Real
open scoped Topology

namespace Q484.Crystal.NeroFirstCopy

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem chain_error_of_ceiling_scale {ι : Type*} {l : Filter ι}
    (X D E Y : ι → ℝ) (b q : ι → ℕ) (a : ℝ) (ha : 0 < a)
    (k : ℕ) (hk : 0 < k)
    (hX : Tendsto X l atTop) (hD : ∀ᶠ i in l, 1 < D i)
    (hRs : Tendsto (fun i => log ((2 : ℝ) ^ ((log (X i) / log 2) ^ 2)) /
      log (D i)) l (𝓝 0))
    (hE : ∀ᶠ i in l, 0 ≤ E i ∧
      E i ≤ (2 : ℝ) ^ (-((⌈X i ^ (10 * k)⌉₊ : ℝ) ^ 350)))
    (hY : ∀ᶠ i in l, 1 ≤ Y i)
    (hb : ∀ᶠ i in l, (b i : ℝ) / (b i + (q i : ℝ)) ≤ D i ^ (-a / 2)) :
    let ρ := fun i => log (1 + 3 * (E i / Y i)) / log 2 +
      (b i : ℝ) / (b i + (q i : ℝ))
    Tendsto (fun i => ρ i * (⌈X i ^ (10 * k)⌉₊ : ℝ) ^ 101) l (𝓝 0) ∧
      ∀ᶠ i in l, ρ i ≤ 2 / 3 := by
  have scale := chain_ceiling_scale X D k hk hX hD hRs
  exact chain_error_of_log_scale (fun i => (⌈X i ^ (10 * k)⌉₊ : ℝ))
    D E Y b q a ha scale.1 hD scale.2 hE hY hb

end Q484.Crystal.NeroFirstCopy
