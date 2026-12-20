import Q484.JointCrystal.ManyPairExtend

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height.ComplexFactor Matrix
noncomputable section
set_option maxHeartbeats 1600000
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (h : Fin d ≃ Letter ι) (A : Frame ℂ) (U : ι → Frame ℂ)

theorem manyPairPeriodRow (x : Fin d → ℂ) (i : Option ι × Fin 2) (r : Fin 2) :
    (manyPairPeriod h A U *ᵥ (Fin.cons 0 x : Fin (d+1) → ℂ)) (logIndex (manyPairIndex h) i r) =
      manyPairRow h A U i r x := by
  let B := fun a : Option ι => (2 * Real.pi * Complex.I : ℂ) • (a.elim A U)⁻¹
  calc
    _ = (leftFamily B *ᵥ (x ∘ h.symm)) (i.1,r,i.2) := by
      rw [manyPairIndex_log,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
      simp only [manyPairPeriod_succ_zero,zero_mul,zero_add,manyPairPeriod_succ_succ,
        Fin.cons_succ,Equiv.apply_symm_apply]
      exact Fintype.sum_equiv h _ (fun j => leftFamily B (i.1,r,i.2) j * x (h.symm j))
        (fun j => by simp [B])
    _ = _ := by
      rw [manyLeft_apply]
      simp only [B,Matrix.smul_apply,smul_eq_mul,Function.comp_apply,manyPairRow,
        LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply]

theorem manyPairCompat :
    let Z₀ := manyPairForms h A U
    let f := periodForms (manyPairIndex h) (manyPairPeriod h A U) (fun _ => false)
    ∀ x : Fin d → ℂ, f.x (Fin.cons 0 x) = Z₀.x x ∧
      (∀ i, f.z i (Fin.cons 0 x) = Z₀.z i x) ∧
      (∀ i, f.t i (Fin.cons 0 x) = Z₀.t i x) ∧
      (∀ i j, f.γ i j (Fin.cons 0 x) = Z₀.γ i j x) := by
  intro Z₀ f x
  refine ⟨?_,fun i => manyPairPeriodRow h A U x i 0,
    fun i => manyPairPeriodRow h A U x i 1,fun _ j => Empty.elim j⟩
  change (manyPairPeriod h A U *ᵥ (Fin.cons 0 x : Fin (d+1) → ℂ)) 0 = 0
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  simp

#print axioms manyPairCompat
end
end Q484.JointCrystal

