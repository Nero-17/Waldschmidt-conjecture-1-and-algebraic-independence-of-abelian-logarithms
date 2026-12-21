import Mathlib

namespace Q484.JointCrystal

variable {K I : Type*} [NormedField K]

/- Lines 1960–1970. I indexes the nonzero prime-to-p torsion points
   together with a choice of generator. The zero-marking bound, jet
   estimate and Taylor identification are inputs. -/
theorem cm_torsion_translation_disk
    (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (M P : ℝ) (hM : 1 ≤ M) (hP : 1 ≤ P)
    (jet : I → ℕ → K)
    (hj : ∀ i n, ‖jet i n‖ ≤ M ^ (1 + n))
    (hf : ∀ n : ℕ, ‖(n.factorial : K)⁻¹‖ ≤ P ^ n) :
    ∃ r : ℝ, 0 < r ∧ ∀ i : I, ∀ z : K, ‖z‖ ≤ r →
      (∀ n : ℕ, ‖jet i n / (n.factorial : K) * z ^ n‖ ≤ M * (1 / 2 : ℝ) ^ n) ∧
      (∀ y : K, HasSum (fun n : ℕ => jet i n / (n.factorial : K) * z ^ n) y →
        ‖y‖ ≤ M) := by
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hp : 0 < P := lt_of_lt_of_le zero_lt_one hP
  refine ⟨(1 / 2) / (M * P), by positivity, ?_⟩
  intro i z hz
  have hsmall : M * P * ‖z‖ ≤ 1 / 2 := by
    rw [mul_comm (M * P)]
    exact (le_div_iff₀ (by positivity : 0 < M * P)).mp hz
  have hb (n : ℕ) :
      ‖jet i n / (n.factorial : K) * z ^ n‖ ≤ M * (1 / 2 : ℝ) ^ n := by
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
    calc
      _ ≤ M ^ (1 + n) * P ^ n * ‖z‖ ^ n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (hj i n) (hf n) (norm_nonneg _) (by positivity)) (by positivity)
      _ = M * (M * P * ‖z‖) ^ n := by rw [pow_add, pow_one, mul_pow, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hsmall n) hm.le
  refine ⟨hb, ?_⟩
  intro y hy
  have hs (s : Finset ℕ) : ‖∑ n ∈ s, jet i n / (n.factorial : K) * z ^ n‖ ≤ M := by
    induction s using Finset.induction_on with
    | empty => simpa using hm.le
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hu _ _).trans (max_le ((hb a).trans
        (mul_le_of_le_one_right hm.le (pow_le_one₀ (by norm_num) (by norm_num)))) ih)
  change Filter.Tendsto
    (fun s : Finset ℕ => ∑ n ∈ s, jet i n / (n.factorial : K) * z ^ n)
    Filter.atTop (nhds y) at hy
  exact le_of_tendsto hy.norm (Filter.Eventually.of_forall hs)

end Q484.JointCrystal
