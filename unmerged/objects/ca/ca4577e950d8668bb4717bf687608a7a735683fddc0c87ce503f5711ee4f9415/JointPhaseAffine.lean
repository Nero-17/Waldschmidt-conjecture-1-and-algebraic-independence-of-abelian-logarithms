import Q484.JointCrystal.CurveBoxAtStage
import Q484.FourierCut.ActualChart

namespace Q484.CrystalFull
open Q484.FourierCut Q484.JointCrystal Q484.Crystal Q484.Height Matrix
open scoped Classical
set_option maxHeartbeats 2800000

variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d : ℕ}
    (h : Fin d ≃ Col I (PairIndex I)) (U B : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I (PairIndex I) → ℂ) (c : Cross I (PairIndex I) ℂ)

theorem joint_scalar_direction (w : Fin d → ℂ) :
    (∑ j, w j • symbolDirections (curveBoxBasis h U B m c) j) (h.symm .scalar) =
      U.det * w (h.symm .scalar) / (2 * Real.pi * Complex.I) := by
  let P := periodMatrix U * jetMatrix B m c
  have he : (∑ j, P .scalar (h j) * w j) = U.det * w (h.symm .scalar) := by
    have ht : (P *ᵥ (w ∘ h.symm)) .scalar = U.det * w (h.symm .scalar) := by
      unfold P periodMatrix jetMatrix
      rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
      rfl
    rw [← ht]
    simp only [Matrix.mulVec, dotProduct]
    simpa using Equiv.sum_comp h (fun j => P .scalar j * w (h.symm j))
  rw [← he,Finset.sum_apply,Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [Pi.smul_apply, smul_eq_mul, symbolDirections,curveBoxBasis,
    transpose_apply,submatrix_apply,Equiv.apply_symm_apply,P]
  ring

theorem joint_scalar_chart (hU : U.det = 2 * Real.pi * Complex.I)
    (x : Fin d → ℂ) (r : ℝ) (w : Fin d → ℂ) :
    (x + ∑ j, ((r : ℂ) * w j) • symbolDirections (curveBoxBasis h U B m c) j)
      (h.symm .scalar) = x (h.symm .scalar) + (r : ℂ) * w (h.symm .scalar) := by
  rw [Pi.add_apply, joint_scalar_direction h U B m c (fun j => (r : ℂ) * w j),hU]
  have hn : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  rw [mul_div_cancel_left₀ _ hn]

theorem joint_direction_radius (v : Fin d → Fin d → ℂ) {ρ : ℝ} (hr : 0 < ρ) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : Fin d → ℂ, ‖t‖ < R → ‖∑ j, t j • v j‖ ≤ ρ := by
  let M : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun z => ∑ j, z j • v j
      map_add' := by intros; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_smul, smul_eq_mul] }
  obtain ⟨R,hR,h⟩ := Metric.continuousAt_iff.mp
    (M.toContinuousLinearMap.continuous.continuousAt (x := 0)) ρ hr
  refine ⟨R,hR,fun t ht => ?_⟩
  have he : ‖M t‖ < ρ := by simpa using h (show dist t 0 < R by simpa using ht)
  exact he.le

end Q484.CrystalFull
