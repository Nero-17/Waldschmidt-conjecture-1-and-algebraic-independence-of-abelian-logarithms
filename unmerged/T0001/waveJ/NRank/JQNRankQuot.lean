import Mathlib

namespace Q484.AddChange

variable {R : Type*} [CommRing R]

theorem crt_power_coset (I J : Ideal R) (cop : IsCoprime I J)
    (a b : ℕ) (x y : R) :
    ∃ z : R, ∀ w : R, (w - x ∈ I ^ a ∧ w - y ∈ J ^ b) ↔
      w - z ∈ I ^ a * J ^ b := by
  have h : IsCoprime (I ^ a) (J ^ b) := cop.pow_left.pow_right
  obtain ⟨U, V, hUV⟩ := h
  have hone : (1 : R) ∈ U * I ^ a + V * J ^ b := by
    rw [hUV]
    simp [Ideal.one_eq_top]
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp
    (show (1 : R) ∈ U * I ^ a ⊔ V * J ^ b from hone)
  have hui : u ∈ I ^ a := (show u ∈ U ⊓ I ^ a from Ideal.mul_le_inf hu).2
  have hvj : v ∈ J ^ b := (show v ∈ V ⊓ J ^ b from Ideal.mul_le_inf hv).2
  let z := x + u * (y - x)
  have hzx : z - x ∈ I ^ a := by
    rw [show z - x = (y - x) * u by unfold z; ring]
    exact (I ^ a).mul_mem_left _ hui
  have hzy : z - y ∈ J ^ b := by
    rw [show z - y = (x - y) * v by
      unfold z
      linear_combination (y - x) * huv]
    exact (J ^ b).mul_mem_left _ hvj
  refine ⟨z, fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨hx, hy⟩
    have hi : w - z ∈ I ^ a := by
      rw [show w - z = w - x - (z - x) by abel]
      exact (I ^ a).sub_mem hx hzx
    have hj : w - z ∈ J ^ b := by
      rw [show w - z = w - y - (z - y) by abel]
      exact (J ^ b).sub_mem hy hzy
    have hs := (I ^ a * J ^ b).add_mem (Ideal.mul_mem_mul hui hj)
      (Ideal.mul_mem_mul hi hvj)
    rwa [show u * (w - z) + (w - z) * v = w - z by
      linear_combination (w - z) * huv] at hs
  · intro hw
    have ht : w - z ∈ I ^ a ⊓ J ^ b := Ideal.mul_le_inf hw
    constructor
    · rw [show w - x = w - z + (z - x) by abel]
      exact (I ^ a).add_mem ht.1 hzx
    · rw [show w - y = w - z + (z - y) by abel]
      exact (J ^ b).add_mem ht.2 hzy

theorem crt_power_representative (I J : Ideal R) (cop : IsCoprime I J)
    (a b : ℕ) (x y : R) :
    ∃ z : R, z - x ∈ I ^ a ∧ z - y ∈ J ^ b ∧
      ∀ t ∈ I ^ a * J ^ b, z + t - x ∈ I ^ a ∧ z + t - y ∈ J ^ b := by
  obtain ⟨z, hz⟩ := crt_power_coset I J cop a b x y
  have hr := (hz z).mpr (by rw [sub_self]; exact Ideal.zero_mem _)
  refine ⟨z, hr.1, hr.2, fun t ht => (hz _).mpr ?_⟩
  simpa using ht

theorem crt_finite_power_coset {α : Type*}
    (P : α → Ideal R) (cop : ∀ i j, i ≠ j → IsCoprime (P i) (P j))
    (m d : α → ℕ) (x : α → R) (s : Finset α) :
    ∃ z : R, ∀ w : R, (∀ i ∈ s, w - x i ∈ P i ^ (m i + d i)) ↔
      w - z ∈ ∏ i ∈ s, P i ^ (m i + d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun w => ?_⟩
    simp [Ideal.one_eq_top]
  | @insert i s his ih =>
    obtain ⟨y, hy⟩ := ih
    have cp : IsCoprime (P i) (∏ j ∈ s, P j ^ (m j + d j)) := by
      clear hy
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty]
        exact ⟨0, 1, by simp⟩
      | @insert j t hj ht =>
        rw [Finset.prod_insert hj]
        have hij : i ≠ j := fun h => his (by simp [h])
        have hit : i ∉ t := fun h => his (Finset.mem_insert_of_mem h)
        have hp : IsCoprime (P i) (P j ^ (m j + d j)) := (cop i j hij).pow_right
        exact hp.mul_right (ht hit)
    obtain ⟨z, hz⟩ := crt_power_coset _ _ cp (m i + d i) 1 (x i) y
    refine ⟨z, fun w => ?_⟩
    rw [Finset.prod_insert his, Finset.forall_mem_insert, hy w]
    simpa only [pow_one] using hz w

end Q484.AddChange
