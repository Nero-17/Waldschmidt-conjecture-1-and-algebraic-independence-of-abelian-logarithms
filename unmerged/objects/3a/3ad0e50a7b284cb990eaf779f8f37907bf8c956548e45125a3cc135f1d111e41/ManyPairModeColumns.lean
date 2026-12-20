import Q484.JointCrystal.ManyPairExtend
import Q484.SingleCrystal.ChainManyModeActual
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.Height.MarkedProjection Q484.Height.ComplexFactor Matrix
noncomputable section
set_option maxHeartbeats 2300000
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (h : Fin d ≃ Letter ι) (A : Q484.CrystalFull.Frame ℂ) (U : ι → Q484.CrystalFull.Frame ℂ)
local notation "τ" => (2*Real.pi*Complex.I : ℂ)

theorem manyPairPeriod_unit (hA : A.det ≠ 0) (hU : ∀ i, (U i).det ≠ 0) :
    IsUnit (manyPairPeriod h A U).det := by
  have ht : τ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hu (B : Q484.CrystalFull.Frame ℂ) (hb : B.det ≠ 0) : (τ • B⁻¹).det ≠ 0 := by
    rw [Matrix.det_smul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact mul_ne_zero (pow_ne_zero _ ht) (inv_ne_zero hb)
  have sub : (manyPairPeriod h A U).submatrix Fin.succ Fin.succ =
      (manyBoxBasis h (τ • A⁻¹) (fun i => τ • (U i)⁻¹))ᵀ := by
    rw [manyBoxBasis,transpose_transpose]
    ext i j
    rw [submatrix_apply,manyPairPeriod_succ_succ,submatrix_apply]
    simp only [leftFamily,Matrix.of_apply]
    cases (h i).1 <;> rfl
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  have hs : (0 : Fin (d+1)).succAbove = Fin.succ := by
    funext j
    simp [Fin.succAbove]
  simp only [manyPairPeriod_zero_succ,manyPairPeriod_zero_zero,mul_zero,zero_mul,
    Finset.sum_const_zero,add_zero,Fin.val_zero,pow_zero,one_mul,hs,sub,Matrix.det_transpose]
  exact manyBoxBasis_unit h _ _ (hu A hA) (fun i => hu (U i) (hU i))

theorem manyPairPeriod_columns
    (Λ η : Option ι × Fin 2 → ℤ × ℤ →+ ℂ)
    (hΛ : ∀ (i : Option ι × Fin 2) (r : Fin 2), τ * (i.1.elim A U)⁻¹ 0 r =
      Λ i (if r = 0 then (1,0) else (0,1)))
    (hη : ∀ (i : Option ι × Fin 2) (r : Fin 2), τ * (i.1.elim A U)⁻¹ 1 r =
      η i (if r = 0 then (1,0) else (0,1)))
    (i : Option ι × Fin 2) (r : Fin 2) (j : Fin (d+1)) :
    manyPairPeriod h A U j (logIndex (manyPairIndex h) i r) =
      (if j = logIndex (manyPairIndex h) i 0 then Λ i (if r = 0 then (1,0) else (0,1)) else 0) +
      (if j = logIndex (manyPairIndex h) i 1 then η i (if r = 0 then (1,0) else (0,1)) else 0) := by
  have hl (k : Fin 2) : logIndex (manyPairIndex h) i k = (h.symm (i.1,k,i.2)).succ := rfl
  simp only [hl]
  cases j using Fin.cases with
  | zero =>
    have hn (k : Fin d) : (0 : Fin (d+1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
    simp only [manyPairPeriod_zero_succ,if_neg (hn _),add_zero]
  | succ j =>
    have hj (x : Letter ι) : j = h.symm x ↔ h j = x := h.eq_symm_apply
    rw [manyPairPeriod_succ_succ]
    simp only [leftFamily,Matrix.of_apply,Equiv.apply_symm_apply,Matrix.smul_apply,smul_eq_mul,
      Fin.succ_inj,hj]
    generalize h j = p
    rcases p with ⟨a,k,b⟩
    fin_cases k <;> by_cases ha : a = i.1 <;> by_cases hb : b = i.2 <;>
      simp [ha,hb,hΛ,hη]

#print axioms manyPairPeriod_unit
#print axioms manyPairPeriod_columns
end
end Q484.JointCrystal


