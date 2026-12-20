import Q484.JointCrystal.ManyPairDirections
import Q484.SingleCrystal.StreamDirectionBox
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height.MarkedProjection Q484.FourierCut Matrix
noncomputable section
set_option maxHeartbeats 1600000
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (h : Fin d ≃ Letter ι) (A : Q484.CrystalFull.Frame ℂ)

theorem streamDirectionRow (hA : A.det ≠ 0) (T : ι → Q484.CrystalFull.Frame ℂ)
    (i : Option ι × Fin 2) (r : Fin 2) (l : Fin d) :
    manyPairRow h A (fun _ => A) i r (symbolDirections (manyBoxBasis h A (fun s => A * T s)) l) =
      if i.1 = (h l).1 ∧ i.2 = (h l).2.2 then (i.1.elim 1 T) r (h l).2.1 else 0 := by
  have hn : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have e : i.1.elim A (fun _ => A) = A := by cases i.1 <;> rfl
  have em : i.1.elim A (fun s => A * T s) = A * (i.1.elim 1 T) := by
    cases i.1 <;> simp
  simp only [manyPairRow,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul,symbolDirections,manyBoxBasis,transpose_apply,submatrix_apply,
    Equiv.apply_symm_apply,leftFamily,Matrix.of_apply,e,em]
  by_cases he : i.1 = (h l).1 ∧ i.2 = (h l).2.2
  · simp only [if_pos he]
    have eq : A⁻¹ * (A * (i.1.elim 1 T)) = i.1.elim 1 T := by
      rw [← mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),one_mul]
    refine Eq.trans (b := (A⁻¹ * (A * (i.1.elim 1 T))) r (h l).2.1) ?_ (by rw [eq])
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun b _ => by field_simp
  · simp [he]

def streamDirectionFrame (L : Type) [Field L] (T : ι → Q484.CrystalFull.Frame L) (l : Fin d) :
    Q484.Height.MarkedProjection.Frame (fun _ : Option ι × Fin 2 => Empty) L :=
  ⟨0,fun i => if i.1 = (h l).1 ∧ i.2 = (h l).2.2 then (i.1.elim 1 T) 0 (h l).2.1 else 0,
    fun i => if i.1 = (h l).1 ∧ i.2 = (h l).2.2 then (i.1.elim 1 T) 1 (h l).2.1 else 0,
    fun _ j => Empty.elim j⟩

#print axioms streamDirectionRow
end
end Q484.JointCrystal
