import Mathlib

namespace Q484.CrystalFull
open PowerSeries

theorem jetModelHensel_complete (R : Type*) [CommRing R] :
    IsAdicComplete (Ideal.span {(X : PowerSeries R)}) (PowerSeries R) where
  haus' f h := by
    ext i
    rw [map_zero]
    have hf : f ∈ (Ideal.span {(X : PowerSeries R)})^(i+1) := by
      simpa [SModEq.sub_mem] using h (i+1)
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,X_pow_dvd_iff] at hf
    exact hf i (Nat.lt_succ_self i)
  prec' f h := by
    refine ⟨PowerSeries.mk (fun i => coeff i (f (i+1))),fun n => ?_⟩
    suffices hf : f n - PowerSeries.mk (fun i => coeff i (f (i+1))) ∈
        (Ideal.span {(X : PowerSeries R)})^n by
      simpa [SModEq.sub_mem] using hf
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,X_pow_dvd_iff]
    intro i hi
    have he : f (i+1) - f n ∈ (Ideal.span {(X : PowerSeries R)})^(i+1) := by
      simpa [SModEq.sub_mem] using h (show i+1 ≤ n from hi)
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,X_pow_dvd_iff] at he
    have eq := he i (Nat.lt_succ_self i)
    rw [map_sub,sub_eq_zero] at eq
    rw [map_sub,coeff_mk,eq,sub_self]

end Q484.CrystalFull
