import JLTreeEventual
import JLTreeLoss
namespace Q484.Crystal.NeroFirstCopy
open Real Filter
set_option maxRecDepth 4096 in
theorem selector_total_loss_eventually_JM {α : Type*} {l : Filter α} {U : α → ℝ}
    (hU : Tendsto U l atTop) {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ j in l, ∀ {ι X : Type} [PseudoMetricSpace X]
    (s : Finset ι) (p x y q : ι → X) (ℓ w z : ι → ℝ) {η γ t W : ℝ} (hg : γ ≤ 1)
    (hl : ∀ i ∈ s, dist (p i) (x i) ≤ η)
    (hr : ∀ i ∈ s, dist (y i) (q i) ≤ η)
    (hs : ∀ i ∈ s, dist (x i) (y i) ≤ ℓ i)
    (mesh : ∀ i ∈ s, 2 * η ≤ ℓ i)
    (length : (∑ i ∈ s, ℓ i) ≤ 1 + 2 * γ)
    (zero : ∀ i ∈ s, dist (p i) (q i) = 0 → z i ≤ w i)
    (directSum : ∀ i ∈ s, 0 < dist (p i) (q i) →
      exp (z i * log 2 / dist (p i) (q i)) ≤
        exp (w i * log 2 / dist (p i) (q i)) +
        exp ((w i * log 2 - 350 * ℓ i * log (U j)) / dist (p i) (q i)))
    (main : (∑ i ∈ s, w i) ≤ W - t * γ / 2 + C * (U j))
    (growth : c * (U j) ^ (60 : ℕ) ≤ t * γ),
    (∑ i ∈ s, z i) < W - t * γ / 4 := by
  filter_upwards [selector_threshold_eventually_JL hU hc C] with j hj
  intro ι X inst s p x y q ℓ w z η γ t W hg hl hr hs mesh length zero directSum main growth
  exact selector_total_loss_JL s p x y q ℓ w z hj.1 hg hl hr hs mesh length zero directSum main growth hj.2
end Q484.Crystal.NeroFirstCopy
