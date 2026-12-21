import JTNSevenRadius
namespace Q484.AddGauss
variable {V : Type*} [NormedAddCommGroup V] [IsUltrametricDist V]

theorem jzNSeven_group_control (F : V → V → V) (C r : ℝ)
    (hC : 0 ≤ C) (hs : C * r ≤ 1) (h0 : F 0 0 = 0)
    (hF : ∀ a b x y, ‖a‖ ≤ r → ‖b‖ ≤ r → ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖(F a x - (a + x)) - (F b y - (b + y))‖ ≤
        C * max (max ‖a‖ ‖x‖) (max ‖b‖ ‖y‖) * max ‖a - b‖ ‖x - y‖)
    :
    (∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖F u v - (u + v)‖ ≤ C * (max ‖u‖ ‖v‖) ^ 2) ∧
    (∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖F u v‖ ≤ r) ∧
    (∀ n : ℕ, n7_recursive_multiple F 0 n = 0) := by
  have hquad (u v : V) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
      ‖F u v - (u + v)‖ ≤ C * (max ‖u‖ ‖v‖) ^ 2 := by
    have hz : ‖(0 : V)‖ ≤ r := by rw [norm_zero]; exact (norm_nonneg u).trans hu
    have hm : 0 ≤ max ‖u‖ ‖v‖ := (norm_nonneg u).trans (le_max_left _ _)
    simpa [h0, max_eq_left hm, sq, mul_assoc] using hF u 0 v 0 hu hz hv hz

  refine ⟨hquad, ?_, ?_⟩
  · intro u v hu hv
    have hm := max_le hu hv
    have hn : 0 ≤ max ‖u‖ ‖v‖ := (norm_nonneg u).trans (le_max_left _ _)
    have he : ‖F u v - (u + v)‖ ≤ r := by
      refine (hquad u v hu hv).trans ?_
      rw [sq, ← mul_assoc]
      exact (mul_le_of_le_one_left hn ((mul_le_mul_of_nonneg_left hm hC).trans hs)).trans hm
    calc
      _ = ‖(F u v - (u + v)) + (u + v)‖ := by rw [sub_add_cancel]
      _ ≤ r := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le he ((IsUltrametricDist.norm_add_le_max _ _).trans hm))
  · intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [n7_recursive_multiple, ih, h0]
end Q484.AddGauss
