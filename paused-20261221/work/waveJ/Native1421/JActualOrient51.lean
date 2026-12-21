import Mathlib
namespace Q484.Perimeter
noncomputable section
set_option maxHeartbeats 1600000

def turn51 (a b c : ℝ × ℝ) : ℝ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

private theorem balance51 (A B C D : ℝ × ℝ) :
    turn51 B C D • A + turn51 A B D • C =
      turn51 A C D • B + turn51 A B C • D := by
  apply Prod.ext <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, turn51] <;>
    ring

theorem cross51 (A B C D : ℝ × ℝ)
    (abc : 0 < turn51 A B C) (abd : 0 < turn51 A B D)
    (acd : 0 < turn51 A C D) (bcd : 0 < turn51 B C D) :
    (segment ℝ A C ∩ segment ℝ B D).Nonempty := by
  have hsum : turn51 B C D + turn51 A B D = turn51 A C D + turn51 A B C := by
    unfold turn51
    ring
  have hp := add_pos bcd abd
  let r := (turn51 B C D + turn51 A B D)⁻¹
  have hr : 0 < r := inv_pos.mpr hp
  refine ⟨r • (turn51 B C D • A + turn51 A B D • C), ?_, ?_⟩
  · refine ⟨_,_,(mul_pos hr bcd).le,(mul_pos hr abd).le,?_,?_⟩
    · rw [← mul_add]
      exact inv_mul_cancel₀ hp.ne'
    · rw [smul_add,smul_smul,smul_smul]
  · refine ⟨_,_,(mul_pos hr acd).le,(mul_pos hr abc).le,?_,?_⟩
    · rw [← mul_add, ← hsum]
      exact inv_mul_cancel₀ hp.ne'
    · rw [balance51,smul_add,smul_smul,smul_smul]

theorem interior51 (O A B C : ℝ × ℝ)
    (hab : 0 < turn51 O A B) (hbc : 0 < turn51 O B C)
    (hac : 0 < turn51 O A C) (habc : turn51 A B C ≤ 0) :
    B ∈ convexHull ℝ ({O,A,C} : Set (ℝ × ℝ)) := by
  have hsum : turn51 O B C + turn51 O A B - turn51 A B C = turn51 O A C := by
    unfold turn51
    ring
  have hs := add_pos hbc hab
  have hO : O ∈ convexHull ℝ ({O,A,C} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
  have hA : A ∈ convexHull ℝ ({O,A,C} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
  have hC : C ∈ convexHull ℝ ({O,A,C} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
  have cv := convex_convexHull ℝ ({O,A,C} : Set (ℝ × ℝ))
  have hAC := cv hA hC (div_nonneg hbc.le hs.le) (div_nonneg hab.le hs.le)
    (by rw [← add_div,div_self hs.ne'])
  have hB := cv hO hAC (div_nonneg (neg_nonneg.mpr habc) hac.le) (div_nonneg hs.le hac.le)
    (by rw [← add_div, div_eq_iff hac.ne', one_mul]; linarith only [hsum])
  have he : (-turn51 A B C / turn51 O A C) • O +
      ((turn51 O B C + turn51 O A B) / turn51 O A C) •
        ((turn51 O B C / (turn51 O B C + turn51 O A B)) • A +
        (turn51 O A B / (turn51 O B C + turn51 O A B)) • C) = B := by
    apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp [hac.ne',hs.ne'] <;> unfold turn51 <;> ring
  rwa [he] at hB
end
end Q484.Perimeter
