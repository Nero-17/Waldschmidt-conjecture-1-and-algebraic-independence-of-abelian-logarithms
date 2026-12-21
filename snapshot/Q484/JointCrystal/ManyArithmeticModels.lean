import Q484.JointCrystal.ManyArithmeticCut

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Scales Q484.General Filter Module
variable {σ : Type} [Fintype σ] [DecidableEq σ] {h : ℕ}

theorem manyArithmetic_models {b : ℕ} (hb : 0 < b) (c : Words σ h → ℚ) :
    ∀ᶠ r in atTop, ∀ (j : ℕ) (F : Set (Words σ h → ℤ)),
    (∀ f ∈ F, ∀ w, (f w).natAbs ≤ 2^prevBits b r j) →
    ∀ {I : Type} (Z : I → Words σ h → ℂ) (m : ℕ) (goal : Prop),
    let V := equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c)
    (finrank ℚ V < finrank ℚ (equationSpace ℚ F) →
      ∀ n : ℕ, ∀ B : Module.Basis (Fin n) ℤ (rationalLattice V),
      (∀ i w, |(B i : Words σ h → ℤ) w| ≤ (2:ℤ)^Q484.Scales.count b r j) →
      V = Submodule.span ℚ (Set.range fun i => fun w => ((B i : Words σ h → ℤ) w : ℚ)) →
      (∀ i, ∃ z ∈ Submodule.span ℂ ((fun v : Words σ h → ℚ => fun w => (v w : ℂ)) ''
        (V : Set _)), ‖Z i - z‖ ≤ ((2:ℝ)^(m^4))⁻¹) → goal) →
    equationSpace ℂ F ⊓ LinearMap.ker (rationalFunctional ℂ c) < equationSpace ℂ F →
    ∀ y : I → Words σ h → ℂ, (∀ i, y i ∈ equationSpace ℂ F) →
    (∀ i, rationalFunctional ℂ c (y i) = 0) →
    (∀ i, ‖Z i - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹) → goal := by
  filter_upwards [section_basis hb rfl (rationalFunctional ℚ c)] with r hr
  intro j F hF I Z m goal V build proper y hy hk near
  obtain ⟨n,B,hB,span⟩ := hr j F hF
  refine build (rational_section_rank F c proper) n B hB span ?_
  intro i
  refine ⟨y i,?_,near i⟩
  unfold V
  rw [← rational_section_complexify]
  exact ⟨hy i,hk i⟩

end Q484.JointCrystal
