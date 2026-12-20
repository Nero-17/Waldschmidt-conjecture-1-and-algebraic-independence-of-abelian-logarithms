import Q484.MixedFull.MarkedPeriodRows
import Q484.MixedFull.TorusGridValue

namespace Q484.Mixed
open Q484.Readout Q484.Main Q484.FourierCut Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {I T : Type} [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T] {d : ℕ}
local notation "τ" => (2*Real.pi*Complex.I : ℂ)
local notation "A" => I ⊕ T

def markLinear (e : Fin d ≃ Letter A) : (Fin d → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) (e.symm (.inl ()))

def gridWeight (e : Fin d ≃ Letter A) (a : T → ℤ) (i : Fin d) : ℤ :=
  ∑ r, (a r) * (if e i = .inr (.inl (.inr r)) then 1 else 0)

omit [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T] in
theorem markLinear_center {N : ℕ} [NeZero N] (e : Fin d ≃ Letter A) (y : FullGrid A N) :
    markLinear e (fun j => (gridPoint (fullGridEquiv _ N y ∘ e) j : ℂ)) = (y.1.val : ℂ) / N := by
  change (gridPoint (fullGridEquiv _ N y ∘ e) (e.symm (.inl ())) : ℂ) = _
  unfold Q484.FourierCut.gridPoint
  simp only [Function.comp_apply, Equiv.apply_symm_apply, Complex.ofReal_div,
    Complex.ofReal_natCast]
  rfl

theorem markedDirections (e : Fin d ≃ Letter A) (a : T → ℤ)
    (Ψ : Matrix I I ℂ) (z : A → ℂ) :
    let M := ((periodDiagonal τ (τ • period Ψ τ⁻¹) * jetMatrix z).submatrix e e)ᵀ
    let t := e.symm (.inl ())
    (∀ i, markLinear e (symbolDirections M i) = if i=t then 1 else 0) ∧
    (∀ i, torusGridLinear e a (symbolDirections M i) =
      (gridWeight e a i : ℂ) - if i=t then ∑ r, (a r : ℂ) * z (.inr r) else 0) := by
  intro M t
  have hτ : τ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have he (i : Fin d) : e i = .inl () ↔ i=t := e.eq_symm_apply.symm
  constructor
  · intro i
    change symbolDirections M i t = _
    simp only [symbolDirections,M,t,transpose_apply,submatrix_apply,Equiv.apply_symm_apply,
      (markedPeriodRows _ z (mixedPeriodRow Ψ) (e i)).1, he i]
    split <;> simp [hτ]
  · intro i
    rw [torusGridLinear_apply]
    simp only [symbolDirections,M,transpose_apply,submatrix_apply,Equiv.apply_symm_apply,
      (markedPeriodRows _ z (mixedPeriodRow Ψ) (e i)).2, he i]
    unfold gridWeight
    push_cast
    by_cases h : i=t
    · rw [if_pos h, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [if_pos h]
      field_simp
    · rw [if_neg h, sub_zero]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [if_neg h,sub_zero]
      field_simp

#print axioms markedDirections
end
end Q484.Mixed
