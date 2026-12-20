import Q484.HeightFull.HValueExp
import Q484.HeightDisk.FrameRatio
import Q484.HeightDisk.UnitOps
import Q484.HeightDisk.SigmaExp
import Q484.HeightGrid.HJet

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
set_option maxHeartbeats 900000

theorem jet_hValue_exp [CompleteSpace K] (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (x : ℕ → K) (b : K) (S : PowerSeries K)
    (hx : ∀ n, ‖x n‖ ≤ ((p:ℝ)^3)^(n+1)) (hb : ‖b‖ ≤ (p:ℝ)^3)
    (hs : UnitBound ((p:ℝ)^3) S)
    (q : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) :
    hValue (S * hExpSeries (hJetKernel x b)) q =
      hValue S q * NormedSpace.exp (hValue (hJetKernel x b) q) := by
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_lt.le
  have hp0 : 0 < (p:ℝ) := zero_lt_one.trans_le hp1
  have hp3 : 1 ≤ (p:ℝ)^3 := one_le_pow₀ hp1
  have hk : ∀ n, ‖coeff n (hJetKernel x b)‖ ≤ ((p:ℝ)^4)^n := by
    intro n
    rw [hJetKernel, coeff_mk]
    match n with
    | 0 => simp
    | 1 =>
      simp only [norm_neg, pow_one]
      exact hb.trans (pow_le_pow_right₀ hp1 (by decide : 3 ≤ 4))
    | m+2 =>
      have h := hJet_div_bound (x m) (m+2) 0 hp3
        ((hx m).trans (pow_le_pow_right₀ hp3 (by omega))) (inv_pos.mpr hp0) (hJet_factorial p K)
      rw [div_inv_eq_mul, ← pow_succ] at h
      simpa using h
  have he : UnitBound ((p:ℝ)^5) (hExpSeries (hJetKernel x b)) := by
    rw [show (p:ℝ)^5 = (p:ℝ)^4*p by ring]
    exact sigmaExp_bound p _ _ (one_le_pow₀ hp1) (hJetKernel_zero x b) hk
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.out.two_le
  have hr : ∀ n : ℕ, n < 6 → (p:ℝ)^n * ‖q‖ < 1 := by
    intro n hn
    refine (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (p:ℝ)^n)).trans_lt ?_
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ (by linarith) hn
  rw [hValue_mul (hValue_summable (A:=1) (fun n => by simpa using hs.2 n)
    (by positivity) (hr 3 (by decide))) (hValue_summable (A:=1)
    (fun n => by simpa using he.2 n) (by positivity) (hr 5 (by decide))),
    hValue_exp p _ (hJetKernel_zero x b) hk q hq]

theorem translated_hValue_exp [CompleteSpace K] (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (A T : PowerSeries K) (a₁ b₂ : K)
    (hA : constantCoeff A = 1) (ha : ∀ n, ‖coeff n A‖ ≤ 1)
    (ht : UnitBound (p:ℝ) T) (ha₁ : coeff 1 A = -a₁)
    (ht₁ : coeff 1 T = -a₁ / 2) (hb₂ : ‖b₂‖ ≤ 1)
    {x y b : ℕ → K} {g₂ u v : K} (jet : HJet x y b g₂)
    (hx : ‖x 0‖ ≤ (p:ℝ)^2) (hy : ‖y 0‖ ≤ (p:ℝ)^2)
    (hb : ‖b 0‖ ≤ (p:ℝ)^2) (hg : ‖g₂ / 2‖ ≤ (p:ℝ)^3)
    (hu : ‖u‖ ≤ ((p:ℝ)^6)⁻¹) (hv : ‖v‖ ≤ ((p:ℝ)^6)⁻¹) (q : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) :
    let S := scalarSeries (longX A T b₂) *
      hExpSeries (hJetKernel (jetShift x u) (jetShiftB b u v 0))
    hValue S q = hValue (sSeries (longX A T b₂)) q / hValue (sigmaSeries (longX A T b₂)) q *
      NormedSpace.exp (hValue (hJetKernel (jetShift x u) (jetShiftB b u v 0)) q) := by
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have hp3 : 1 ≤ (p:ℝ)^3 := one_le_pow₀ hp1
  have h23 : (p:ℝ)^2 ≤ (p:ℝ)^3 := pow_le_pow_right₀ hp1 (by decide)
  obtain ⟨hxu,_,hbu⟩ := translateJet_bounds p jet (hx.trans h23)
    ((hy.trans h23).trans (le_self_pow₀ hp3 (by decide : (2:ℕ) ≠ 0)))
    (hb.trans h23) (hg.trans (le_self_pow₀ hp3 (by decide : (3:ℕ) ≠ 0))) hu hv
  obtain ⟨_,_,_,hs,_,he,hc⟩ := longUnits p A T a₁ b₂ hA ha ht ha₁ ht₁ hb₂
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.out.two_le
  dsimp only
  rw [jet_hValue_exp p _ _ _ hxu hbu hc q hq]
  exact congrArg (fun a => a * _) (unitRatio hp2 (hs.mono (one_le_pow₀ hp1)
    (pow_le_pow_right₀ hp1 (by decide))) he hq)
#print axioms translated_hValue_exp
end Q484.HeightDisk
