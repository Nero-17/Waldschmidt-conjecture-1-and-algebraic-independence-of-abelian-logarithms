import JMapSevenN6Cutoff
import JMapBridgeN6MeanFactoredJetOperator

namespace Q484.PackSeven
open Q484.Projection Metric

/- N6Mean 在 n6MeanFactoredJetOperator 的局部均值输入处调用本引理。
以 value sec 代 E，以原图截断乘积、截面和修正代表代 P、S、V。
用同一标架的中心值代 u，代入截断定义、分母模长和两条平凡化等式，
消去外管的 cut = 1、修正可微性和两项中心范数。连续性与积分界由
原图的局部估计提供，外管半径取 κ / M。 -/
theorem n6CutSectionRepresentative {g M : ℕ} {X : Type*} {η κ : ℝ} (hη : 0 < η)
    (metric normH : (Fin g → ℂ) → ℝ) (center : X → Fin g → ℂ)
    (den f cut v E u : X → ℂ) (P S V : X → (Fin g → ℂ) → ℂ)
    (hden : ∀ x, normH (center x) = ‖den x‖)
    (hcut : ∀ x, cut x = (n6Cut η normH (center x) : ℂ))
    (hE : ∀ x, E x = cut x * f x * den x ^ M - v x)
    (hu : ∀ x, ‖u x‖ = metric (center x))
    (hV : ∀ x y, V x y = P x y - S x y)
    (hP : ∀ x, P x (center x) * u x ^ M = cut x * f x * den x ^ M)
    (hS : ∀ x, S x (center x) * u x ^ M = E x)
    (dP : ∀ x, ∀ y ∈ closedBall (center x) (κ / M),
      2 * η < normH y → DifferentiableAt ℂ (P x) y)
    (dS : ∀ x, ∀ y ∈ closedBall (center x) (κ / M), DifferentiableAt ℂ (S x) y) :
    (∀ x, 2 * η ≤ ‖den x‖ → cut x = 1) ∧
    (∀ x, ∀ y ∈ closedBall (center x) (κ / M),
      2 * η < normH y → DifferentiableAt ℂ (V x) y) ∧
    (∀ x, ‖v x‖ = ‖V x (center x)‖ * metric (center x) ^ M) ∧
    (∀ x, ‖E x‖ = ‖S x (center x)‖ * metric (center x) ^ M) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have h : 2 * η ≤ normH (center x) := by rw [hden]; exact hx
    rw [hcut, n6Cut_one hη h, Complex.ofReal_one]
  · intro x y hy hout
    have eq : V x = P x - S x := funext (hV x)
    rw [eq]
    exact (dP x y hy hout).sub (dS x y hy)
  · intro x
    have eq : V x (center x) * u x ^ M = v x := by
      rw [hV, sub_mul, hP, hS, hE, sub_sub_cancel]
    rw [← eq, norm_mul, norm_pow, hu]
  · intro x
    rw [← hS x, norm_mul, norm_pow, hu]

#print axioms n6CutSectionRepresentative
end Q484.PackSeven
