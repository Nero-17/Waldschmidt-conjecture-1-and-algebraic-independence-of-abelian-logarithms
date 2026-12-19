import Q484.SignedFull.MarkedFamilyShift
namespace Q484.HeightGrid
open NumberField Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial
noncomputable section
variable {I J F : Type} [Field F] [NumberField F]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem cm_signed_entry (r : ℕ)
    (φ : MvPolynomial (MarkParam I J) F →+* ℂ) (D : MvPolynomial (MarkParam I J) F)
    (T : Word I J r → MvPolynomial (MarkParam I J) F)
    (z : ℂ) (y : Word I J r → ℂ) {δ ε tolerance : ℝ}
    (shift : ‖φ D - z‖ ≤ δ)
    (residual : ‖z - ∑ w, φ (T w) * pureCoordinates (2*r) (direction I J ℂ) w‖ ≤ ε)
    (size : ε * ‖y‖ + (δ + ε) * ‖y (fun _ => .scalar)‖ ≤ tolerance) :
    let M := absorbScalar r z (φ ∘ T)
    ∃ (M₀ : Word I J r → ℂ) (δ₀ ε₀ : ℝ),
      (∑ w, M w * y w) = ∑ w, M₀ w * y w ∧
      ‖φ (rename id D) - ∑ w, M₀ w * pureCoordinates (2*r) (direction I J ℂ) w‖ ≤ δ₀ ∧
      ∑ w, ‖M₀ w - φ (T w)‖ ≤ ε₀ ∧
      ε₀ * ‖y‖ + (δ₀ + ε₀) * ‖y (fun _ => .scalar)‖ ≤ tolerance := by
  intro M
  refine ⟨M,δ,ε,rfl,?_,?_,size⟩
  · rw [rename_id,AlgHom.id_apply,← absorbScalar_eq]
    exact shift
  · rw [Finset.sum_eq_single_of_mem (fun _ => .scalar) (Finset.mem_univ _)]
    · simpa only [M,absorbScalar,Function.comp_apply,if_true,add_sub_cancel_left] using residual
    · intro w _ hw
      simp [M,absorbScalar,hw]

end
end Q484.HeightGrid
