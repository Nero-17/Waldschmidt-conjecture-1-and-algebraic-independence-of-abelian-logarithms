import JMAppDecay
import JPAppError

open Filter Real Asymptotics
open scoped Topology

namespace Q484.Crystal.NeroFirstCopy

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem chain_binary_dimension_bound {ι : Type*} {l : Filter ι}
    (U DY : ι → ℝ) (hu : ∀ᶠ i in l, 0 ≤ U i)
    (hy : ∀ᶠ i in l, 1 ≤ DY i)
    (h : (fun i => log (DY i) / log 2) =O[l] (fun i => U i ^ 101)) :
    ∃ C : ℝ, ∀ᶠ i in l, 1 ≤ DY i ∧ log (DY i) ≤ C * U i ^ 101 := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c * log 2, ?_⟩
  filter_upwards [hc.bound, hu, hy] with i hi hui hyi
  change ‖log (DY i) / log 2‖ ≤ c * ‖U i ^ 101‖ at hi
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hui 101)] at hi
  have h₂ : 0 < log 2 := Real.log_pos (by norm_num)
  refine ⟨hyi, ?_⟩
  exact ((div_le_iff₀ h₂).mp ((le_abs_self _).trans hi)).trans (by apply le_of_eq; ring)

theorem chain_ceiling_diameter_endpoint {ι : Type*} {l : Filter ι}
    (X D E Y DY diam : ι → ℝ) (b q : ι → ℕ) (a : ℝ) (ha : 0 < a)
    (k : ℕ) (hk : 0 < k) (B : ℝ)
    (hX : Tendsto X l atTop) (hD : ∀ᶠ i in l, 1 < D i)
    (hRs : Tendsto (fun i => log ((2 : ℝ) ^ ((log (X i) / log 2) ^ 2)) /
      log (D i)) l (𝓝 0))
    (hE : ∀ᶠ i in l, 0 ≤ E i ∧
      E i ≤ (2 : ℝ) ^ (-((⌈X i ^ (10 * k)⌉₊ : ℝ) ^ 350)))
    (hY : ∀ᶠ i in l, 1 ≤ Y i)
    (hb : ∀ᶠ i in l, (b i : ℝ) / (b i + (q i : ℝ)) ≤ D i ^ (-a / 2))
    (hy : ∀ᶠ i in l, 1 ≤ DY i)
    (hsize : (fun i => log (DY i) / log 2) =O[l]
      (fun i => (⌈X i ^ (10 * k)⌉₊ : ℝ) ^ 101))
    (hd : ∀ᶠ i in l, 0 ≤ diam i ∧ diam i ≤ B) :
    let ρ := fun i => log (1 + 3 * (E i / Y i)) / log 2 +
      (b i : ℝ) / (b i + (q i : ℝ))
    ∀ᶠ i in l, ρ i ≤ 2 / 3 ∧ ρ i * (diam i * (log (DY i) / log 2)) ≤ 1 := by
  intro ρ
  have h := chain_error_of_ceiling_scale X D E Y b q a ha k hk hX hD hRs hE hY hb
  obtain ⟨C, hc⟩ := chain_binary_dimension_bound
    (fun i => (⌈X i ^ (10 * k)⌉₊ : ℝ)) DY
    (Eventually.of_forall fun _ => Nat.cast_nonneg _) hy hsize
  exact h.2.and (chain_diameter_error_eventually_le_one ρ
    (fun i => (⌈X i ^ (10 * k)⌉₊ : ℝ)) DY diam C B h.1 hc hd)

end Q484.Crystal.NeroFirstCopy
