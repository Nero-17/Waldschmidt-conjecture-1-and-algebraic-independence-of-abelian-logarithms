import JDirectAppRows
namespace Q484.Unnumbered

theorem frame_nonsingular1444 {E : ℕ} (hE : 0 < E)
    (C Z accelerated F : Matrix (Fin (2^E)) (Fin (2^E)) ℝ) (frame : Z = 1 + F)
    (first : ∀ u v, ∃ a : ℤ, |Z u v - accelerated u v - C u v -
      (2:ℝ)^(100*E) * a| ≤ 1/(2:ℝ)^(100*E))
    (second : ∀ u v, ∃ b : ℤ, |F u v - accelerated u v -
      (2:ℝ)^(20*E) * b| ≤ 1/(2:ℝ)^(19*E)) :
    ∃ G L : Matrix (Fin (2^E)) (Fin (2^E)) ℝ, 1 = C + G + L ∧
      (∀ i j, ∃ a : ℤ, G i j = (2 : ℝ) ^ (4 * E) * a) ∧
      (∀ i j, |L i j| ≤ 1 / (2 : ℝ) ^ (4 * E)) ∧
      (∀ i, (∑ j, |L i j|) ≤ 1 / (2 : ℝ) ^ (3 * E)) ∧
      (C + G).det ≠ 0 := by
  obtain ⟨G,L,hI,hG,hL,hrow⟩ :=
    frame_rows1431 hE C Z accelerated F frame first second
  refine ⟨G,L,hI,hG,hL,hrow,?_⟩
  have hCG : C + G = 1 - L := eq_sub_of_add_eq hI.symm
  rw [hCG]
  intro hd
  obtain ⟨x, hx, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hker
  have hn : (Finset.univ : Finset (Fin (2 ^ E))).Nonempty :=
    ⟨⟨0, by positivity⟩, Finset.mem_univ _⟩
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun j => |x j|) hn
  have htop : ∀ j, |x j| ≤ |x k| := fun j => hk j (Finset.mem_univ j)
  have hb : |(L.mulVec x) k| ≤ (1 / (2 : ℝ)^(3 * E)) * |x k| := by
    change |∑ j, L k j * x j| ≤ _
    calc
      _ ≤ ∑ j, |L k j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |L k j| * |x k| := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (htop j) (abs_nonneg _)
      _ = (∑ j, |L k j|) * |x k| := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow k) (abs_nonneg _)
  rw [← hker] at hb
  have hlt : 1 / (2 : ℝ)^(3 * E) < 1 :=
    (div_lt_one (by positivity)).2 (one_lt_pow₀ (by norm_num) (by omega))
  have hz : |x k| = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne (abs_nonneg (x k)) (Ne.symm hne)
    exact (not_lt_of_ge hb) (by simpa only [one_mul] using mul_lt_mul_of_pos_right hlt hpos)
  apply hx
  funext j
  exact abs_eq_zero.mp (le_antisymm ((htop j).trans_eq hz) (abs_nonneg _))

end Q484.Unnumbered
