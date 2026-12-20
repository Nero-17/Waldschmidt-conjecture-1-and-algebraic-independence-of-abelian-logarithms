import Q484.HeightFull.ChosenHLogDerivative
import Q484.HeightFull.ChosenTotalExpDeriv
import Q484.HeightFull.ChosenTorusUnit
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull MvPowerSeries
noncomputable section
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    [CompleteSpace K] [IsUltrametricDist K]
    (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ) (g₂ : F)
    (z : MarkParam I J → K) (row col : J → I) (S : PowerSeries F)
    (y : I → Fin 3 → K) (e : Fin d ≃ Col I J) (j : J)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1600000

theorem chosenTorusDeriv (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (sign : Bool) (i : Fin d) (B : MvPowerSeries (Fin d) K)
    (ha : ‖constantCoeff (chosenPhysicalCenterLog x σ n z row col e j +
      chosenPhysicalH σ g₂ z (chosenPhysicalMoving σ n g₂ y e (row j)) (col j))‖ ≤ ((p:ℝ)^2)⁻¹) :
    let w := chosenPhysicalMoving σ n g₂ y e (row j)
    let E := MvPolynomial.eval₂Hom (C.comp σ) w
    let q := z (.inl (.inl (col j,0)))
    let v := chosenPhysicalTangent (σ (n:F)) (Pi.single (e i) 1)
    let D := C (v (.center j)) + (B - C (z (.inr (col j)))) * C (v (.log (row j) 0))
    (∀ k, Summable (fun m : ℕ => coeff k (C q ^ (m+1) * E (psiHKernel g₂ m)))) →
    (∀ k, HasSum (fun m : ℕ => coeff k (C q ^ (m+1) *
      -(C (((m+1).factorial:K)⁻¹) * E ((hjetField (psiHZ g₂) 0)^[m] (MvPolynomial.X 1)))))
      (coeff k B)) →
    pderiv i (chosenTorusEnd x σ n g₂ z row col S y e j sign) =
      chosenTorusEnd x σ n g₂ z row col S y e j sign * (if sign then D else -D) := by
  intro w E q v D hs hB
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 := zero_lt_one.trans hp1
  have hrm : (p:ℝ)*((p:ℝ)^2)⁻¹ < 1 := by
    rw [← div_eq_mul_inv,div_lt_one (by positivity),pow_two]
    exact lt_mul_self hp1
  have hf (i : ℕ) : ‖((i.factorial : K)⁻¹)‖ ≤ (p:ℝ)^i := by
    rw [norm_inv]
    simpa only [one_div,inv_pow,inv_inv] using
      (one_div_le_one_div_of_le (by positivity) (hJet_factorial p K i))
  let a := chosenPhysicalCenterLog x σ n z row col e j + chosenPhysicalH σ g₂ z w (col j)
  have hd : pderiv i a = D := chosenHLogDerivative x σ n g₂ z row col y e j i B hs hB
  have ha' : ‖constantCoeff (if sign then a else -a)‖ ≤ ((p:ℝ)^2)⁻¹ := by
    split
    · exact ha
    · rw [map_neg,norm_neg]; exact ha
  have he := chosenTotalExpDeriv _ i (by positivity) ha' hp0.le hrm hf
  have hh : pderiv i (if sign then a else -a) = (if sign then D else -D) := by
    split <;> simp [hd]
  rw [hh] at he
  unfold chosenTorusEnd
  rw [Derivation.leibniz,he,Derivation.leibniz,pderiv_C,pderiv_C]
  simp only [smul_eq_mul,mul_zero,add_zero,mul_assoc,a,w]
#print axioms chosenTorusDeriv
end
end Q484.Signed.Direct

