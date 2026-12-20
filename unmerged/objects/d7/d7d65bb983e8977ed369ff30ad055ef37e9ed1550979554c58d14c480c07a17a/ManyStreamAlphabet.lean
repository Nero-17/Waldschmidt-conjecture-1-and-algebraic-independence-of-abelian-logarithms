import Q484.JointCrystal.ManyStreamExpand
import Q484.HeightFull.ActiveWaveCorrect
namespace Q484.CompareFull
open Q484.Smooth Q484.Tensor Q484.MovingCompare
noncomputable section
variable {K Y : Type} [Field K] [Fintype Y] [DecidableEq Y]

theorem manyStreamLeft (τ : K →+* ℂ) (raw U : Matrix Y Y K) (ideal : Matrix Y Y ℂ)
    {bad : ℕ} {ε : ℝ}
    (hleft : ∃ A E : Matrix Y Y ℂ, raw.map τ = ideal + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε) :
    ∃ A E : Matrix Y Y ℂ, (raw * U).map τ = ideal + A + E ∧
      A.rank ≤ bad + (1-U).rank ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  obtain ⟨A,E,ha,hr,he⟩ := hleft
  refine ⟨A + ((-raw) * (1-U)).map τ,E,?_,?_,he⟩
  · rw [Matrix.neg_mul,Matrix.mul_sub,Matrix.mul_one,neg_sub]
    have h : (raw * U - raw).map τ = (raw * U).map τ - raw.map τ := by
      ext i j
      simp only [Matrix.map_apply,Matrix.sub_apply,map_sub]
    rw [h,ha]
    abel
  · refine (rankSumBound _ _).trans (Nat.add_le_add hr ((mapped_rank_le _ τ).trans
      (Matrix.rank_mul_le_right _ _)))


theorem manyStreamBad {x C : ℝ} {c bad : ℕ} {U : Matrix Y Y K}
    (hx : 1 ≤ x) (hb : (bad:ℝ) ≤ C*(x^30)⁻¹*Fintype.card Y)
    (hU : ((1-U).rank : ℝ)*x^31 ≤ (Fintype.card Y:ℝ)*(2*(c:ℝ))) :
    ((bad+(1-U).rank:ℕ):ℝ) ≤ (C+2*(c:ℝ))*(x^30)⁻¹*Fintype.card Y := by
  rw [Nat.cast_add,add_mul,add_mul]
  refine add_le_add hb ?_
  rw [mul_right_comm,← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < x^30)).mpr
  rw [mul_comm (2*(c:ℝ))]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide : 30 ≤ 31))
    (Nat.cast_nonneg _)).trans hU


#print axioms manyStreamLeft
#print axioms manyStreamBad
end
end Q484.CompareFull





