import Q484.JointCrystal.ManyPairInverse
import Q484.HeightComplex.FrameManyGrid
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height.MarkedProjection Q484.FourierCut Matrix
noncomputable section
set_option maxHeartbeats 1600000
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (h : Fin d ≃ Letter ι) (A : Q484.CrystalFull.Frame ℂ) (U : ι → Q484.CrystalFull.Frame ℂ)

def manyPairRow (i : Option ι × Fin 2) (r : Fin 2) : (Fin d → ℂ) →ₗ[ℂ] ℂ :=
  ∑ b : Fin 2, ((2 * Real.pi * Complex.I) * (i.1.elim A U)⁻¹ r b) •
    (LinearMap.proj (h.symm (i.1,b,i.2)) : (Fin d → ℂ) →ₗ[ℂ] ℂ)

def manyPairForms : FrameForms (fun _ : Option ι × Fin 2 => Empty) d :=
  ⟨0,fun i => manyPairRow h A U i 0,fun i => manyPairRow h A U i 1,fun _ j => Empty.elim j⟩

def manyPairUnit (L : Type) [Field L] (l : Fin d) :
    Q484.Height.MarkedProjection.Frame (fun _ : Option ι × Fin 2 => Empty) L :=
  ⟨0,fun i => if (i.1,0,i.2) = h l then 1 else 0,
    fun i => if (i.1,1,i.2) = h l then 1 else 0,fun _ j => Empty.elim j⟩

theorem manyPairRow_direction (hA : A.det ≠ 0) (hU : ∀ i, (U i).det ≠ 0)
    (i : Option ι × Fin 2) (r : Fin 2) (l : Fin d) :
    manyPairRow h A U i r (symbolDirections (manyBoxBasis h A U) l) =
      if (i.1,r,i.2) = h l then 1 else 0 := by
  have hn : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hu : IsUnit (i.1.elim A U).det := by
    rw [isUnit_iff_ne_zero]
    cases i.1 with
    | none => exact hA
    | some j => exact hU j
  simp only [manyPairRow,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul,symbolDirections,manyBoxBasis,transpose_apply,submatrix_apply,
    Equiv.apply_symm_apply,leftFamily,Matrix.of_apply]
  by_cases he : i.1 = (h l).1 ∧ i.2 = (h l).2.2
  · simp only [if_pos he]
    have eq := congrArg (fun M : Q484.CrystalFull.Frame ℂ => M r (h l).2.1)
      (Matrix.nonsing_inv_mul (i.1.elim A U) hu)
    simp only [Matrix.mul_apply,Matrix.one_apply] at eq
    refine Eq.trans (b := ∑ b : Fin 2, (i.1.elim A U)⁻¹ r b * (i.1.elim A U) b (h l).2.1) ?_ ?_
    · exact Finset.sum_congr rfl fun b _ => by field_simp
    · rw [eq]
      simp [Prod.ext_iff,he.1,he.2]
  · have ne : (i.1,r,i.2) ≠ h l := fun e => he ⟨congrArg Prod.fst e,congrArg (fun x => x.2.2) e⟩
    simp [he,ne]

#print axioms manyPairRow_direction
end
end Q484.JointCrystal
