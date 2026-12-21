import Q484.Curve.RR00Canonical
import Q484.Curve.RR00RR
import Q484.Curve.RR00Weak

namespace Q484.Curve

theorem rr00All {X : Type*} (l : (X →₀ ℤ) → ℕ) (R : X →₀ ℤ) (g : ℕ)
    (hg : 0 < g) (constants : l 0 = 1)
    (positive : ∀ d, 0 < l d →
      (l d : ℤ) - l (R - d) = stollDegree d + 1 - (g : ℤ))
    (eff : ∀ d : X →₀ ℤ, (∀ x, 0 ≤ d x) →
      (l d : ℤ) - l (R - d) = stollDegree d + 1 - (g : ℤ))
    (step : ∀ d x, l (d + Finsupp.single x 1) ≤ l d + 1) :
    ∀ d, (l d : ℤ) - l (R - d) = stollDegree d + 1 - (g : ℤ) := by
  have canonical := rr00Canonical R stollDegree l g hg (map_zero stollDegree)
    constants positive
  exact rr00RR R stollDegree l g (fun d => map_sub stollDegree R d) canonical.2
    (rr00Weak l R g eff step) positive

#print axioms rr00All

end Q484.Curve
