import JTAppRho
import JVAppBudget

namespace Q484.Crystal.NeroFirstCopy
open Filter Real Asymptotics Q484.Spectral
open scoped Topology

/- Lines 5233–5235. Apply the comparison only after reaching its entropy range. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem rounded_selector_eventual_contradiction25 {ι : Type*} {l : Filter ι} [l.NeBot]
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
    (hd : ∀ᶠ i in l, 0 ≤ diam i ∧ diam i ≤ B)
    (J : ι → Type*) (s : ∀ i, Finset (J i)) (mass len excess : ∀ i, J i → ℝ)
    (w M t γ L : ι → ℝ) (c A C : ℝ) (hc : 0 < c) :
    let U := fun i => (⌈X i ^ (10 * k)⌉₊ : ℝ)
    let ρ := fun i => log (1 + 3 * (E i / Y i)) / log 2 +
      (b i : ℝ) / (b i + (q i : ℝ))
    (∀ᶠ i in l, c * U i ^ 60 ≤ t i * γ i ∧
      M i ≤ w i - t i * γ i / 2 + A * U i + ∑ j ∈ s i, excess i j ∧ 0 ≤ L i ∧ L i ≤ C * U i) →
    (∀ᶠ i in l, (∀ j ∈ s i, 0 ≤ mass i j) ∧
      (∀ j ∈ s i, mass i j ≤ 2 * len i j) ∧
      (∑ j ∈ s i, len i j) ≤ U i ∧
      (∀ j ∈ s i, mass i j = 0 → excess i j ≤ 0) ∧
      (∀ j ∈ s i, 0 < mass i j → excess i j ≤ mass i j *
        logb 2 (1 + (2 : ℝ) ^ (-350 * len i j * logb 2 (U i) / mass i j)))) →
    (∀ᶠ i in l, ρ i ≤ 2 / 3 →
      w i ≤ M i + ρ i * (diam i * (log (DY i) / log 2)) + L i * patternEntropy (ρ i)) →
    False := by
  intro U ρ budget images comparison
  have hu : Tendsto U l atTop := (chain_ceiling_scale X D k hk hX hD hRs).1
  have endpoint := chain_ceiling_diameter_endpoint X D E Y DY diam b q a ha k hk B
    hX hD hRs hE hY hb hy hsize hd
  have impossible : ∀ᶠ _i in l, False := by
    filter_upwards [hu.eventually (eventually_ge_atTop (1 : ℝ)),
      hu.eventually (eventually_gt_atTop (2 * (A + 2 + C * (log 3 / log 2) + 1) / c)),
      hE, hY, endpoint, budget, images, comparison] with i hi hlarge he hyi hep hbud him hcomp
    have hr : 0 ≤ ρ i := by
      have he0 := he.1
      have hy0 : 0 < Y i := by linarith
      have hlog := Real.log_nonneg (show 1 ≤ 1 + 3 * (E i / Y i) from
        le_add_of_nonneg_right (by positivity))
      exact add_nonneg (div_nonneg hlog (Real.log_nonneg (by norm_num))) (by positivity)
    obtain ⟨hm, hml, hlen, hz, hp⟩ := him
    exact rounded_chain_selector_contradiction25 (s i) (mass i) (len i) (excess i)
      (A := A) hc hi hlarge hbud.1 hm hml hlen hz hp hbud.2.1 hep.2
      hbud.2.2.1 hbud.2.2.2 hr hep.1 (hcomp hep.1)
  exact impossible.exists.choose_spec

end Q484.Crystal.NeroFirstCopy


