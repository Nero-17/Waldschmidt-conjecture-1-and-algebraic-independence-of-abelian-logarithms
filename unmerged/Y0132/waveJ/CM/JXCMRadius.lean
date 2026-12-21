import JVCMDisk
namespace Q484.JointCrystal
theorem cm_disk_radius_nonzero {F : Type*} [NormedField F] [CompleteSpace F]
    (hu : ∀ x y : F, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (a : ℕ → F) (C R : ℝ) (hR : 0 ≤ R)
    (ha : ∀ n, ‖a n‖ ≤ C * R^n) (hc : a 0 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : F, ‖q‖ < δ → (∑' j, a j * q^j) ≠ 0 := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (ha 0)
  have hp := norm_pos_iff.mpr hc
  refine ⟨min 1 (‖a 0‖ / (C + 1)) / (R + 1), by positivity, ?_⟩
  intro q hδ
  have h := (lt_div_iff₀ (by positivity : 0 < R + 1)).mp hδ
  have h' : R * ‖q‖ < min 1 (‖a 0‖ / (C + 1)) :=
    lt_of_le_of_lt (by nlinarith [norm_nonneg q]) h
  apply cm_disk_nonvanishing hu a q C R hR ha (h'.trans_le (min_le_left _ _))
  have hc' := (lt_div_iff₀ (by positivity : 0 < C + 1)).mp (h'.trans_le (min_le_right _ _))
  nlinarith [mul_nonneg hR (norm_nonneg q)]

theorem cm_finite_denominators {F I : Type*} [NormedField F] [CompleteSpace F]
    (hu : ∀ x y : F, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (a : I → ℕ → F) (C R : I → ℝ) (hR : ∀ i, 0 ≤ R i)
    (ha : ∀ i n, ‖a i n‖ ≤ C i * R i^n) (hc : ∀ i, a i 0 ≠ 0) (s : Finset I) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : F, ‖q‖ < δ → ∀ i ∈ s, (∑' j, a i j * q^j) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨d, hd, hds⟩ := ih
    obtain ⟨e, he, hei⟩ := cm_disk_radius_nonzero hu (a i) (C i) (R i) (hR i) (ha i) (hc i)
    refine ⟨min d e, lt_min hd he, ?_⟩
    intro q hq j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hei q (hq.trans_le (min_le_right _ _))
    · exact hds q (hq.trans_le (min_le_left _ _)) j hj
end Q484.JointCrystal
