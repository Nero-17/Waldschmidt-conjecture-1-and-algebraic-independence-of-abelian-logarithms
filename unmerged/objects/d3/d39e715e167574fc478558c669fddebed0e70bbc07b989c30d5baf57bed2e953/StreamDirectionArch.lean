import Q484.SingleCrystal.StreamDirectionInverse
namespace Q484.CompareFull
open Q484.JointCrystal Q484.CrystalFull Q484.Crystal Matrix
open scoped Matrix.Norms.Operator
variable {S : Type} [Fintype S] [DecidableEq S] {d : ℕ}
    (h : Fin d ≃ Letter S) (A : Frame ℂ)

private theorem streamFrameEntry (B : Frame ℂ) (i j : Fin 2) : ‖B i j‖ ≤ ‖B‖ := by
  rw [Matrix.linfty_opNorm_def]
  change ((‖B i j‖₊ : NNReal) : ℝ) ≤ _
  apply NNReal.coe_le_coe.mpr
  exact (Finset.single_le_sum (f := fun k => ‖B i k‖₊)
    (fun _ _ => zero_le) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun r => ∑ k, ‖B r k‖₊) (Finset.mem_univ i))

theorem streamDirectionArch (ha : A.det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : ℝ), 0 ≤ H → ∀ (z : S → Fin 5 → ℂ), (∀ i j, ‖z i j‖ ≤ H) →
      let M := manyBoxBasis h A (fun u => A * fiveShears (z u))
      ∃ Z : Matrix (Fin d) (Fin d) ℂ, Z * M = 1 ∧
        (∀ i j, ‖M i j‖ ≤ C * (1+H)^5) ∧ (∀ i j, ‖Z i j‖ ≤ C * (1+H)^5) := by
  have hc : 0 ≤ shearConstant := by unfold shearConstant; positivity
  let b := 1 + ‖A‖ + ‖A‖ * shearConstant^5
  have hb : 0 < b := by unfold b; positivity
  refine ⟨max b (‖A.det⁻¹‖ * b),lt_of_lt_of_le hb (le_max_left _ _),?_⟩
  intro H hH z hz M
  have bounds (s : Option S) (i j : Fin 2) :
      ‖(s.elim A (fun u => A * fiveShears (z u))) i j‖ ≤ b * (1+H)^5 := by
    cases s with
    | none =>
      refine (streamFrameEntry A i j).trans ?_
      exact (show ‖A‖ ≤ b by unfold b; nlinarith [mul_nonneg (norm_nonneg A) (pow_nonneg hc 5)]).trans
        (le_mul_of_one_le_right hb.le (one_le_pow₀ (le_add_of_nonneg_right hH)))
    | some s =>
      refine (streamFrameEntry (A * fiveShears (z s)) i j).trans ((norm_mul_le _ _).trans ?_)
      refine (mul_le_mul_of_nonneg_left (fiveShears_norm _ _ (hz s)) (norm_nonneg A)).trans ?_
      rw [mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  obtain ⟨Z,hinv,hfor,hback⟩ := streamDirectionInverse h A (fun i => fiveShears (z i)) ha
    (fun i => fiveShears_det _) (b * (1+H)^5) (by positivity) bounds
  refine ⟨Z,hinv,fun i j => (hfor i j).trans ?_,fun i j => (hback i j).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

#print axioms streamDirectionArch
end Q484.CompareFull
