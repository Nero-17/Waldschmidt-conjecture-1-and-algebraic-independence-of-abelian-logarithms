import Q484.CrystalFull.ManyRead

namespace Q484.JointCrystal
open Q484.CrystalFull
variable {σ : Type}

theorem manyNormalize_coord (h : ℕ) (F : Frame ℂ) (U : σ → Frame ℂ)
    (hf : F.det ≠ 0) (he : ∀ i, F.det = (U i).det)
    (r c : Fin 2) (hn : F r c ≠ 0) :
    let F' := (F r c)⁻¹ • F
    let U' := fun i => (F r c)⁻¹ • U i
    pairColumn h F' U' (fun _ => (none,r,c)) = 1 ∧
    F'.det ≠ 0 ∧ (∀ i, F'.det = (U' i).det) ∧
    ∀ i, F'⁻¹ * U' i = F⁻¹ * U i := by
  intro F' U'
  have det : F'.det ≠ 0 := by
    unfold F'
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hn)) hf
  refine ⟨?_,det,?_,?_⟩
  · apply Finset.prod_eq_one
    intro j _
    change (F r c)⁻¹ * F r c = 1
    exact inv_mul_cancel₀ hn
  · intro i
    unfold F' U'
    rw [Matrix.det_smul,Matrix.det_smul,he i]
  · intro i
    have eq : F' * (F⁻¹ * U i) = U' i := by
      unfold F' U'
      rw [Matrix.smul_mul,← Matrix.mul_assoc,Matrix.mul_nonsing_inv F (isUnit_iff_ne_zero.mpr hf),
        Matrix.one_mul]
    rw [← eq,← Matrix.mul_assoc,Matrix.nonsing_inv_mul F' (isUnit_iff_ne_zero.mpr det),
      Matrix.one_mul]

theorem manyNormalize (h : ℕ) (F : Frame ℂ) (U : σ → Frame ℂ)
    (hf : F.det ≠ 0) (he : ∀ i, F.det = (U i).det) :
    ∃ (F' : Frame ℂ) (U' : σ → Frame ℂ) (e : Words σ h),
      pairColumn h F' U' e = 1 ∧ F'.det ≠ 0 ∧ (∀ i, F'.det = (U' i).det) ∧
        ∀ i, F'⁻¹ * U' i = F⁻¹ * U i := by
  have ne : ∃ r c, F r c ≠ 0 := by
    by_contra! hz
    apply hf
    simp [Matrix.det_fin_two,hz]
  obtain ⟨r,c,hn⟩ := ne
  exact ⟨(F r c)⁻¹ • F,fun i => (F r c)⁻¹ • U i,fun _ => (none,r,c),
    manyNormalize_coord h F U hf he r c hn⟩

end Q484.JointCrystal
