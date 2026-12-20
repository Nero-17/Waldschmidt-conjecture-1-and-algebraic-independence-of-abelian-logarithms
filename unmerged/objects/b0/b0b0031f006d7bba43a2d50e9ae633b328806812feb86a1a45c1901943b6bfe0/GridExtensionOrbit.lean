import Q484.HeightFull.GridSigmaValue
import Q484.HeightFull.SigmaExtensionFrame

namespace Q484.Height.MarkedProjection
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem gridExtensionOrbit {A C L : Type} [AddCommGroup A] [AddCommGroup C] [Field L]
    [Algebra L ℂ] (D : SigmaExtension A L) (ι : A →+ C) (u : ℂ →+ C)
    (S : ℂ → ℂ) (log : A → ℂ) (law : ∀ a, u (log a) = ι a)
    (realize : ∀ a b c, algebraMap L ℂ ((D.μ a b c).toMul : L) =
      sigmaMultiply S (log a) (log b) (log c))
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
    (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
    (b : A) (x x₀ : D.Point b) (s : L) {z q t a v w η y u₀ z₀ : ℂ}
    {j N : ℕ} [NeZero N]
    (hz : S z ≠ 0) (hq : S q ≠ 0) (hplus : S (z+q) ≠ 0)
    (harg : q = N • u₀) (ht : t = j * v + η / N) (ha : a = j * w + y)
    (hb : (D.coordinates ι u S log law realize h exactness).value b x₀ z₀ q =
      Complex.exp (w-v*q))
    (ho : (D.coordinates ι u S log law realize h exactness).value b x z q =
      (D.coordinates ι u S log law realize h exactness).value b x₀ z₀ q ^ j *
      Complex.exp (-(η*u₀)+y)) :
    algebraMap L ℂ (s * (x.value.toMul : L)) =
      Complex.exp a * (algebraMap L ℂ s * S (z+q) / (S z * S q) * Complex.exp (-(t*q))) := by
  rw [map_mul]
  exact gridRationalSigma (D.rationalFrame ι u S log law realize) h exactness
    D.rigid D.next b x hz hq hplus rfl (gridOrbitExponential harg ht ha hb ho)

#print axioms gridExtensionOrbit
end Q484.Height.MarkedProjection
