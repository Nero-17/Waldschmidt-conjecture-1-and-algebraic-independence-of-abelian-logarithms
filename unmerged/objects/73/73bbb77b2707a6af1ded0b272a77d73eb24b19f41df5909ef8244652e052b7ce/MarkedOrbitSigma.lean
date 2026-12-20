import Q484.Height.BernardiDisc
import Q484.HeightDisk.LongUnits
import Q484.HeightGrid.HValue

namespace Q484.HeightFull
open PowerSeries Q484.Height Q484.HeightGrid Q484.HeightDisk Q484.Signed
variable {K : Type} [NormedField K] [CharZero K]

theorem markedOrbitSigmaSeries {F R : PowerSeries K} (h : F = 1 + X^2 * R) :
    bernardiSeries R = X * sigmaSeries F := by
  have e : bernardiPrimitive (bernardiPrimitive (-R)) = sigmaLog F := by
    ext n
    match n with
    | 0 => simp [sigmaLog,bernardiPrimitive]
    | 1 => simp [sigmaLog,bernardiPrimitive]
    | n+2 =>
      rw [sigmaLog_coeff,h,map_add,coeff_one,if_neg (by omega),zero_add,
        pow_two,mul_assoc,coeff_succ_X_mul,coeff_succ_X_mul]
      simp only [bernardiPrimitive,coeff_mk,map_neg,Nat.cast_succ,div_div]
      rw [mul_comm ((n : K) + 1)]
  unfold bernardiSeries
  rw [e]
  rfl

theorem markedOrbitSigma {F R : PowerSeries K} (h : F = 1 + X^2 * R) (z : K) :
    bernardiSum R z = z * hValue (sigmaSeries F) z := by
  unfold bernardiSum hValue
  rw [markedOrbitSigmaSeries h, ← tsum_mul_left]
  let f := fun n : ℕ => coeff n (X * sigmaSeries F) * z ^ n
  have eq : (∑' n, f (Nat.succ n)) = ∑' n, f n := by
    apply Function.Injective.tsum_eq Nat.succ_injective
    intro n hn

    cases n with
    | zero => simp [Function.mem_support, f, coeff_zero_eq_constantCoeff] at hn ⊢
    | succ n => first | exact ⟨n,rfl⟩ | exact (hn ⟨n,rfl⟩).elim
  rw [← eq]
  apply tsum_congr
  intro n
  simp only [f,coeff_succ_X_mul,pow_succ]
  ring
#print axioms markedOrbitSigma
end Q484.HeightFull


