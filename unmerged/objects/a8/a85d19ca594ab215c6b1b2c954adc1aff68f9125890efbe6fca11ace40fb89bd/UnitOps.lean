import Mathlib

namespace Q484.HeightDisk

open PowerSeries

variable {K : Type*} [NormedField K] {p q : ℝ} {a b : PowerSeries K}

/-- The scalar units in the small disk computation of §6. -/
def UnitBound (p : ℝ) (a : PowerSeries K) : Prop :=
  constantCoeff a = 1 ∧ ∀ n : ℕ, ‖coeff n a‖ ≤ p ^ n

theorem UnitBound.mono (ha : UnitBound p a) (hp : 1 ≤ p) (hpq : p ≤ q) :
    UnitBound q a :=
  ⟨ha.1, fun n => (ha.2 n).trans (pow_le_pow_left₀ (zero_le_one.trans hp) hpq n)⟩

variable [IsUltrametricDist K]

private theorem sum_bound {ι : Type*} (s : Finset ι) (f : ι → K)
    (hp : 0 ≤ p) (h : ∀ i ∈ s, ‖f i‖ ≤ p) : ‖∑ i ∈ s, f i‖ ≤ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))))

theorem UnitBound.mul (ha : UnitBound p a) (hb : UnitBound p b) (hp : 1 ≤ p) :
    UnitBound p (a * b) := by
  refine ⟨by rw [map_mul, ha.1, hb.1, one_mul], fun n => ?_⟩
  rw [coeff_mul]
  apply sum_bound _ _ (pow_nonneg (zero_le_one.trans hp) _)
  intro ij hij
  rw [norm_mul]
  exact (mul_le_mul (ha.2 ij.1) (hb.2 ij.2) (norm_nonneg _)
    (pow_nonneg (zero_le_one.trans hp) _)).trans (by
      rw [← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hij])

theorem UnitBound.of_mul_eq_one (ha : UnitBound p a) (hp : 1 ≤ p)
    (hab : a * b = 1) : UnitBound p b := by
  have hc : constantCoeff b = 1 := by
    have e : constantCoeff (a * b) = constantCoeff (1 : PowerSeries K) := congrArg (fun x : PowerSeries K => constantCoeff x) hab

    rwa [map_mul, map_one, ha.1, one_mul] at e
  refine ⟨hc, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn, coeff_zero_eq_constantCoeff, hc]
    have e : (1 - a) * b = b - 1 := by rw [sub_mul, one_mul, hab]
    have d : coeff n ((1 - a) * b) = coeff n (b - 1) := congrArg (fun x : PowerSeries K => coeff n x) e

    rw [map_sub, coeff_one, if_neg hn, sub_zero, coeff_mul] at d
    rw [← d]
    apply sum_bound _ _ (pow_nonneg (zero_le_one.trans hp) _)
    rintro ⟨i,j⟩ hij
    have he : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    change ‖coeff i (1 - a) * coeff j b‖ ≤ p ^ n
    by_cases hi : i = 0
    · simp [hi, coeff_zero_eq_constantCoeff, ha.1, pow_nonneg (zero_le_one.trans hp)]
    rw [map_sub, coeff_one, if_neg hi, zero_sub, norm_mul, norm_neg]
    exact (mul_le_mul (ha.2 i) (ih j (by omega)) (norm_nonneg _)
      (pow_nonneg (zero_le_one.trans hp) _)).trans (by rw [← pow_add, he])

theorem UnitBound.inv (ha : UnitBound p a) (hp : 1 ≤ p) : UnitBound p a⁻¹ :=
  ha.of_mul_eq_one hp (PowerSeries.mul_inv_cancel a (by rw [ha.1]; exact one_ne_zero))

end Q484.HeightDisk



