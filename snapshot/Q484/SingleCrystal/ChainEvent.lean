import Q484.MovingCompare.OrbitUpper
import Q484.Upper.NodeSamples

namespace Q484.SingleCrystal
open Q484.MovingCompare Q484.Scales Q484.Upper Finset Filter
open scoped Classical

set_option maxHeartbeats 3200000

theorem eventual_complement_upper {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (degree : ℕ) :
    ∀ᶠ n in atTop, ∀ {F K Γ : Type} [Field F] [NumberField F] [Field K] [NumberField K]
      [Algebra F K] [IsScalarTower ℚ F K] [FiniteDimensional F K] [IsGalois F K]
      [Fintype (K ≃ₐ[F] K)] (P : Q484.Spectral.PlanarInput Γ)
      (fw : Q484.Local.complexBallApproximation K) (event : (K ≃ₐ[F] K) → Prop),
      (∀ g, event g → g ≠ 1) →
      ((badSet event).Nonempty →
        Nonempty (OrbitStream event (auxU k (m n)) (m n) degree
          ((m n:ℝ)*smoothR (m n)^C) (smoothR (m n)) (precision a (m n) (D n)))) →
      ((univ.filter event).card:ℝ) < (D n:ℝ)^(-a)*(Module.finrank ℚ K:ℝ) ∧
      ((univ.filter event).card:ℝ)/(univ : Finset (K ≃ₐ[F] K)).card <
        (Module.finrank ℚ F:ℝ)*(D n:ℝ)^(-a) := by
  filter_upwards [eventual_orbit_upper scale hk ha hC degree] with n upper
  intro F K Γ _ _ _ _ _ _ _ _ _ P fw event hne stream
  have same : badSet event = univ.filter event := by
    ext g
    simp only [badSet, mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨hne g h, h⟩⟩
  rw [← same]
  exact upper P fw event stream

end Q484.SingleCrystal
