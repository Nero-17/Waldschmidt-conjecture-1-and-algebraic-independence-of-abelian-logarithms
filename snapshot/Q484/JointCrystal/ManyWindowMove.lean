import Q484.JointCrystal.ManyUniformMove
import Q484.JointCrystal.ManyStageStart
import Q484.JointCrystal.ManyArithmetic

namespace Q484.JointCrystal
open Q484.Height Q484.Crystal Q484.CrystalFull Filter
attribute [local instance] primeFact
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)

theorem manyWindowMove (h : ℕ) (F : Frame ℂ) (U : σ → Frame ℂ)
    (hf : F.det ≠ 0) (he : ∀ i, F.det = (U i).det) :
    ∃ tests : Finset (Fin 5 → ℤ), ∀ a : ℕ, ∀ᶠ m : ℕ in atTop,
      ∀ W : Submodule ℂ (Words σ h → ℂ),
      ReductionWindow d (GoodPlace d) h W tests →
      ∀ x ∈ W, ‖pairColumn h F U - x‖ ≤ ((2:ℝ)^((m/2)^5))⁻¹ →
      ∀ y : ManyNode σ (m^a), ∃ z ∈ W,
      ‖manyGridVector h F y - z‖ ≤ ((2:ℝ)^(2*m^4))⁻¹ := by
  obtain ⟨tests,C,hc,move⟩ := manyUniformMove d h F U hf he
  refine ⟨tests,?_⟩
  intro a
  filter_upwards [many_move_cost_half a (2*h) (Fintype.card (Words σ h))
    (Fintype.card σ) C hc] with m cost
  intro W win x hx err y
  have he' (i : Words σ h) : ‖x i - pairColumn h F U i‖ ≤ ((2:ℝ)^((m/2)^5))⁻¹ := by
    rw [norm_sub_rev]
    exact (norm_le_pi_norm (pairColumn h F U - x) i).trans err
  obtain ⟨z,hz,hz'⟩ := move _ W win x hx _ he' y
  refine ⟨z,hz,(pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_⟩
  intro i
  rw [Pi.sub_apply,norm_sub_rev]
  exact (hz' i).trans cost

end Q484.JointCrystal

