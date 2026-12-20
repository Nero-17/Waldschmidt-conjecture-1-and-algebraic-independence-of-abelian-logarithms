import Q484.Scales.Absorption
import Q484.MovingCompare.Spaces

namespace Q484.Height
open Q484.Scales Q484.MovingCompare Filter

theorem rankStopSmoothPrice {seq degrees : ℕ → ℕ} (scale : PaperScale seq degrees)
    {r d : ℕ} (_hr : 0 < r) (_hd : 0 < d) (A : ℝ) :
    ∀ᶠ t in atTop, (seq t : ℝ) * (degrees t : ℝ) ^ (2 * exponent d (2*r)) *
      smoothR (seq t) ^ A ≤ (seq t : ℝ) ^ 2 :=
  scale.precision_square (exponent d (2*r)) A

#print axioms rankStopSmoothPrice
end Q484.Height
