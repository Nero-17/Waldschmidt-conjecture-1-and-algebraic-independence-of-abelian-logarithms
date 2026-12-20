import Q484.MovingCompare.Spaces

namespace Q484.MixedSlots
open Q484.Tensor Q484.MovingCompare

def slotMoving {G : Type} {d k m : ℕ}
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (m ^ k)))
    (g : G → (Matrix (Fin d) (Fin d) (ZMod (m ^ k)))ˣ)
    (direction : (Fin k → Fin d) → ℂ) (D η : ℝ) (γ : G) : Prop :=
  ∃ W : Submodule ℚ ((Fin k → Fin d) → ℚ),
    satisfies (relabelGroup (g γ) S) D η W ∧
    Metric.infDist
      (WithLp.toLp 2 direction :
        EuclideanSpace ℂ (Fin k → Fin d))
      (complexSpace W : Set (EuclideanSpace ℂ (Fin k → Fin d))) ≤
        (2 : ℝ) ^ (-2 * ((m : ℝ) * D ^ (2 * exponent d k)))

end Q484.MixedSlots
