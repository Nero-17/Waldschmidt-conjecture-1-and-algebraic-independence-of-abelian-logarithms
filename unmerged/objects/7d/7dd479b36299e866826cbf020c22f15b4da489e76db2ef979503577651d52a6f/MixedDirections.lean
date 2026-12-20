import Q484.MixedFull.MarkedDirections

namespace Q484.ChartPhysical
open Q484.Mixed Q484.Readout Q484.FourierCut Q484.Main Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {U T : Type} [Fintype U] [Fintype T] [DecidableEq U] [DecidableEq T] {d : ℕ}
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)
local notation "A" => U ⊕ T

private theorem mixedMatrixAction (Ψ : Matrix U U ℂ) (z : A → ℂ) (w : Letter A → ℂ) :
    let a := w (.inl ())
    let b := fun i : A => w (.inr (.inl i)) - a * z i
    let c := fun j i : A => w (.inr (.inr (i,j)))
    let D := periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix z
    D.mulVec w = blockColumns (ω*a,(ω • period Ψ ω⁻¹) *ᵥ b,
      fun j => (ω • period Ψ ω⁻¹) *ᵥ c j) := by
  intro a b c D
  let p := (blockColumns (K := ℂ) (ι := A)).symm w
  have hw : blockColumns p = w := LinearEquiv.apply_symm_apply _ _
  rw [← hw]
  unfold D jetMatrix
  rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  change periodDiagonal ω _ *ᵥ coordinateShear (-z) (blockColumns p) = _
  rw [← blockColumns_jetShear]
  exact periodDiagonal_apply _ _ _ _ _

private theorem mixedMatrixSum (e : Fin d ≃ Letter A)
    (D : Matrix (Letter A) (Letter A) ℂ) (ξ : Fin d → ℂ) (j : Letter A) :
    (∑ i, ξ i • symbolDirections (D.submatrix e e)ᵀ i) (e.symm j) =
      (D *ᵥ (ξ ∘ e.symm)) j / ω := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, symbolDirections,
    transpose_apply, submatrix_apply, Equiv.apply_symm_apply, ← mul_div_assoc,
    Matrix.mulVec, dotProduct, Finset.sum_div]
  refine Fintype.sum_equiv e _ _ ?_
  intro i
  simp only [Function.comp_apply, Equiv.symm_apply_apply, mul_comm]

private theorem mixedVectorRow (Ψ : Matrix U U ℂ) (x : A → ℂ) (i : U) :
    ((ω • period Ψ ω⁻¹) *ᵥ x) (.inl i) / ω =
      (Ψ *ᵥ (fun u => x (.inl u))) i := by
  have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hω]
  simp [period, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

theorem mixedDirections (e : Fin d ≃ Letter A) (Ψ : Matrix U U ℂ)
    (z : A → ℂ) (ξ : Fin d → ℂ) :
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix z).submatrix e e)ᵀ
    let v := (∑ i, ξ i • symbolDirections M i) ∘ e.symm
    let w := ξ ∘ e.symm
    let a := w (.inl ())
    v (.inl ()) = a ∧
    (∀ i : U, v (.inr (.inl (.inl i))) =
      (Ψ *ᵥ (fun u => w (.inr (.inl (.inl u))) - a * z (.inl u))) i) ∧
    (∀ r : T, v (.inr (.inl (.inr r))) =
      (w (.inr (.inl (.inr r))) - a * z (.inr r)) / ω) ∧
    (∀ (j : A) (i : U), v (.inr (.inr (.inl i,j))) =
      (Ψ *ᵥ (fun u => w (.inr (.inr (.inl u,j))))) i) ∧
    ∀ (j : A) (r : T), v (.inr (.inr (.inr r,j))) =
      w (.inr (.inr (.inr r,j))) / ω := by
  intro M v w a
  let D := periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix z
  let b := fun i : A => w (.inr (.inl i)) - a * z i
  let c := fun j i : A => w (.inr (.inr (i,j)))
  have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have h (j : Letter A) : v j = blockColumns (ω*a,(ω • period Ψ ω⁻¹) *ᵥ b,
      fun j => (ω • period Ψ ω⁻¹) *ᵥ c j) j / ω :=
    (mixedMatrixSum e D ξ j).trans (congrArg (fun x : Letter A → ℂ => x j / ω)
      (mixedMatrixAction Ψ z w))
  refine ⟨(h _).trans (mul_div_cancel_left₀ a hω),fun i => (h _).trans (mixedVectorRow Ψ b i),
    fun r => (h _).trans ?_,fun j i => (h _).trans (mixedVectorRow Ψ (c j) i),
    fun j r => (h _).trans ?_⟩
  · exact congrArg (fun x : ℂ => x / ω) (mixedPeriodRow Ψ b r)
  · exact congrArg (fun x : ℂ => x / ω) (mixedPeriodRow Ψ (c j) r)

end
end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.mixedDirections
