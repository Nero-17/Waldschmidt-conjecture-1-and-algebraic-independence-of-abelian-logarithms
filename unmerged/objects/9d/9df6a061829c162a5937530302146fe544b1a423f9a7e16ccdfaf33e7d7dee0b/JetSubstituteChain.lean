import Mathlib
namespace Q484.CrystalFull
open MvPowerSeries
variable {σ S F : Type*} [CommRing S] [CommRing F]

theorem jetSubstitute_chain
    (h : PowerSeries S →+* MvPowerSeries σ F)
    (hz : constantCoeff (h PowerSeries.X) = 0)
    (j : σ) (hc : ∀ a, pderiv j (h (PowerSeries.C a)) = 0)
    (f : PowerSeries S) :
    pderiv j (h f) = pderiv j (h PowerSeries.X) * h (PowerSeries.derivative f) := by
  classical
  let E (g : PowerSeries S) :=
    pderiv j (h g) - pderiv j (h PowerSeries.X) * h (PowerSeries.derivative g)
  have shift (g : PowerSeries S) :
      E g = h PowerSeries.X * E (PowerSeries.mk fun n => PowerSeries.coeff (n+1) g) := by
    conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const g]
    simp only [E,map_add,map_mul,Derivation.leibniz,smul_eq_mul,hc,PowerSeries.derivative_C,
      PowerSeries.derivative_X,map_one,map_zero]
    ring
  have van (n : ℕ) (d : σ →₀ ℕ) (hd : d.degree = n) (g : PowerSeries S) :
      coeff d (E g) = 0 := by
    induction n using Nat.strong_induction_on generalizing d g with
    | ind n ih =>
      rw [shift,coeff_mul]
      apply Finset.sum_eq_zero
      intro p hp
      have eq : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases h0 : p.1 = 0
      · rw [h0,coeff_zero_eq_constantCoeff,hz,zero_mul]
      have ne : p.1.degree ≠ 0 := mt (Finsupp.degree_eq_zero_iff _).mp h0
      rw [← eq,map_add] at hd
      have lt : p.2.degree < n := by omega
      rw [ih _ lt p.2 rfl,mul_zero]
  apply sub_eq_zero.mp
  change E f = 0
  ext d
  rw [van _ d rfl f,map_zero]

end Q484.CrystalFull
