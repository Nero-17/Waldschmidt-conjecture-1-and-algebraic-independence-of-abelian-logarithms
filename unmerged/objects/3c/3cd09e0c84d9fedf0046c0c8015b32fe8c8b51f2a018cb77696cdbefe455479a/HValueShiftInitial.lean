import Q484.HeightFull.HValueShiftForm
import Q484.HeightFull.HValueCommonLaw
import Q484.HeightFull.HValueDiskChord
namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 2400000
theorem hValue_shift_initial (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (A T : PowerSeries K) (a₁ b₂ : K)
    (hA : constantCoeff A = 1) (ha : ∀ n, ‖coeff n A‖ ≤ 1)
    (ht : UnitBound (p:ℝ) T) (ha₁ : coeff 1 A = -a₁)
    (ht₁ : coeff 1 T = -a₁ / 2) (hb₂ : ‖b₂‖ ≤ 1)
    (x y b g₂ q : K) (hx : ‖x‖ ≤ (p:ℝ)^2) (hy : ‖y‖ ≤ (p:ℝ)^2)
    (hb : ‖b‖ ≤ (p:ℝ)^2) (hg : ‖g₂ / 2‖ ≤ (p:ℝ)^3)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0)
    (form :
      let U := PowerSeries.mk fun n => initialX x y b g₂ n / n.factorial
      let V := PowerSeries.mk fun n => initialY x y b g₂ n / n.factorial
      let F := longX A T b₂
      let B := C (-2) * ySeries F
      (X^2*C x-F)^2*(X^2*(U+C x)+F) = (X^3*C y-B)^2*C (1/4) ∧
      (X^2*C x-F)*X*(V+C y)=(X^3*C y-B)*(C x-U)) :
    let F := longX A T b₂
    let xq := hValue F q / q^2
    let yq := (-2)*hValue (ySeries F) q / q^3
    let u := jetShift (initialX x y b g₂) q 0
    let v := jetShift (initialY x y b g₂) q 0
    (x-xq)^2*(u+x+xq)=(y-yq)^2/4 ∧ (x-xq)*(v+y)=(y-yq)*(x-u) := by
  obtain ⟨jet,ex,ey,eb⟩ := initial_spec x y b g₂
  rw [← ex] at hx
  rw [← ey] at hy
  rw [← eb] at hb
  obtain ⟨_,⟨hf,_⟩,hB,_⟩ := translated_specializes p A T a₁ b₂ hA ha ht ha₁ ht₁ hb₂
    jet hx hy hb hg hq hq hq hn
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 := zero_lt_one.trans hp1
  have h4 : 1 ≤ (p:ℝ)^4 := one_le_pow₀ hp1.le
  have h24 : (p:ℝ)^2 ≤ (p:ℝ)^4 := pow_le_pow_right₀ hp1.le (by decide)
  have bd := jet.taylor_bound h4 (hx.trans h24)
    ((hy.trans h24).trans (le_self_pow₀ h4 (by decide : (2:ℕ) ≠ 0))) (hb.trans h24)
    ((hg.trans (pow_le_pow_right₀ hp1.le (by decide : (3:ℕ) ≤ 4))).trans
      (le_self_pow₀ h4 (by decide : (3:ℕ) ≠ 0))) (inv_pos.mpr hp0) (hJet_factorial p K)
  simp only [div_inv_eq_mul,← pow_succ] at bd
  have spec (w : ℕ → K) (D : ℝ) (h : ∀ n : ℕ, ‖w n / n.factorial‖ ≤ D*((p:ℝ)^5)^n) :
      let P := PowerSeries.mk fun n => w n / n.factorial
      Specializes q ((p:ℝ)^5) P (hValue P q) := by
    apply Specializes.of_bound hf.1 hf.2.1 (A := D)
    intro n
    simpa only [coeff_mk] using h n
  have e := hValue_shift_form x y hn (spec _ _ fun n => (bd n).1)
    (spec _ _ fun n => (bd n).2.1) hf hB form
  simpa only [jetShift,Nat.zero_add,hValue,coeff_mk] using e
#print axioms hValue_shift_initial
end Q484.HeightDisk
