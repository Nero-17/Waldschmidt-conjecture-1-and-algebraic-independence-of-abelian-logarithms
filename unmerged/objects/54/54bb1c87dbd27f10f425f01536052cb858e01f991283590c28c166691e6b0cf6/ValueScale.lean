import Q484.HeightDisk.ValueRing

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type*} [NormedField K]

theorem rescale_mem_valueRing {a : K} {P : PowerSeries K} (h : P ∈ valueRing a) :
    rescale a P ∈ valueRing (1 : K) := by
  change Summable (fun n : ℕ => ‖coeff n (rescale a P) * (1 : K)^n‖)
  change Summable (fun n : ℕ => ‖coeff n P * a^n‖) at h
  simpa only [coeff_rescale, one_pow, mul_one, one_mul, mul_comm] using h

theorem hValue_rescale (a : K) (P : PowerSeries K) :
    hValue (rescale a P) 1 = hValue P a := by
  unfold hValue
  apply tsum_congr
  intro n
  rw [coeff_rescale, one_pow, mul_one]
  ring

theorem valueHom_rescale [CompleteSpace K] {a : K} {P : PowerSeries K}
    (h : P ∈ valueRing a) :
    valueHom (1 : K) ⟨rescale a P, rescale_mem_valueRing h⟩ = hValue P a :=
  hValue_rescale a P

theorem derivative_rescale (a : K) (P : PowerSeries K) :
    derivative (rescale a P) = C a * rescale a (derivative P) := by
  ext n
  rw [coeff_derivative, coeff_rescale, coeff_C_mul, coeff_rescale, coeff_derivative, pow_succ]
  ring

@[simp] theorem constantCoeff_rescale (a : K) (P : PowerSeries K) :
    constantCoeff (rescale a P) = constantCoeff P := by
  rw [← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff]

@[simp] theorem rescale_constant (a b : K) : rescale a (C b) = C b := by
  ext n
  cases n <;> simp [coeff_rescale, coeff_C]

#print axioms valueHom_rescale
#print axioms derivative_rescale
end Q484.HeightDisk
