import Q484.HeightFull.ChosenGraphSample
namespace Q484.MovingCompare
open Filter Q484.Scales Q484.Stopping Q484.Smooth Q484.Compression Q484.Corners
open Q484.Readout Q484.Main Q484.FourierCut
open scoped Classical Fin.CommRing
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem chosenRankedBasis {M D₀ : ℕ → ℕ} (scale : PaperScale M D₀)
    {k d₀ : ℕ} (hk : 0 < k) (hd₀ : 2 ≤ d₀) :
    ∀ᶠ i in atTop,
    let m₀ := M i
    let N := m₀^k
    let β := Fin ⌈X m₀^3⌉₊
    ∀ {d m : ℕ} [NeZero N]
      (M₀ : Matrix (Fin d) (Fin d) ℂ) (origin : (Fin k → Fin d) → ℂ),
    let full := collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β)
    let κ := Fin k → Fin d
    let F := ↥full → Multiplicative (κ → ZMod N)
    let B := (2:ℝ)^((m₀:ℝ)*smoothR m₀^(d₀-1))
    let H := fun _ : Fin k => M₀
    let h := origin
    ∀ (coord : Fin m ≃ ↥full × κ) (S : AddSubgroup (κ → ZMod N)) [Fintype S],
      ∀ values : κ → ℂ, globalFullTransform H h = values → sampledBounds values m₀ k N S →
    B ≤ (2:ℝ)^((m₀:ℝ)*smoothR m₀^d₀) ∧
    ∃ (f : (Fin m → Fin N) ↪ F) (A : Matrix (↥full → Fin m₀ × Multiplicative S) F ℂ)
      (D : Matrix F (↥full → Fin m₀ × Multiplicative S) ℂ),
      D * A = 1 ∧
      (∀ y i, A y (f i) = ∏ r : ↥full, Complex.exp (2 * Real.pi * Complex.I *
        (∑ p, ((i p).val : ZMod N) * globalLabelValue S coord r (y r).2 p).val / N) *
        characterJet m₀ (∑ p, ((i p).val : ℂ) *
          globalDirectionValue H h (Equiv.refl κ) coord r p) (y r).1) ∧
      (∀ y i, ‖A y i‖ ≤ B) ∧ (∀ i y, ‖D i y‖ ≤ B) := by
  filter_upwards [eventual_marked_orbit_transform_basis scale hk hd₀,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i basis hr
  intro m₀ N β d m nz M₀ origin full κ F B H h coord S _ values hdir hs
  change 1 ≤ smoothR m₀ at hr
  refine ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (Nat.sub_le d₀ 1)) (Nat.cast_nonneg m₀)),?_⟩
  subst values
  exact basis M₀ origin coord S hs
#print axioms chosenRankedBasis
end Q484.MovingCompare
