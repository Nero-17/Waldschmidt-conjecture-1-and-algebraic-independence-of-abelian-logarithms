import Q484.HeightFull.HValueChord
import Q484.HeightDisk.TranslatedDisk
import Q484.HeightDisk.DiskValue
namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 1700000

theorem UnitBound.specializes {r : ℝ} {P : PowerSeries K} (h : UnitBound (r^5) P)
    (hr : 2 ≤ r) {q : K} (hq : ‖q‖ ≤ (r^6)⁻¹) :
    Specializes q (r^5) P (hValue P q) ∧ ‖hValue P q‖ = 1 := by
  have hr1 : 1 < r := by linarith
  have hr0 := zero_lt_one.trans hr1
  have he : r^5 * ‖q‖ < 1 := by
    calc
      _ ≤ r^5 * (r^6)⁻¹ := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = r⁻¹ := by field_simp
      _ < 1 := inv_lt_one_of_one_lt₀ hr1
  exact ⟨Specializes.of_bound (one_le_pow₀ hr1.le) he (A := 1)
    (fun n => by simpa using h.2 n), (h.disk hr le_rfl).1.norm_hValue hq⟩

theorem translated_specializes (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (A T : PowerSeries K) (a₁ b₂ : K)
    (hA : constantCoeff A = 1) (ha : ∀ n, ‖coeff n A‖ ≤ 1)
    (ht : UnitBound (p:ℝ) T) (ha₁ : coeff 1 A = -a₁)
    (ht₁ : coeff 1 T = -a₁ / 2) (hb₂ : ‖b₂‖ ≤ 1)
    {x y b : ℕ → K} {g₂ u v q : K} (jet : HJet x y b g₂)
    (hx : ‖x 0‖ ≤ (p:ℝ)^2) (hy : ‖y 0‖ ≤ (p:ℝ)^2)
    (hb : ‖b 0‖ ≤ (p:ℝ)^2) (hg : ‖g₂ / 2‖ ≤ (p:ℝ)^3)
    (hu : ‖u‖ ≤ ((p:ℝ)^6)⁻¹) (hv : ‖v‖ ≤ ((p:ℝ)^6)⁻¹)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0) :
    let F := longX A T b₂
    let H := scalarSeries F * hExpSeries (hJetKernel (jetShift x u) (jetShiftB b u v 0))
    let r := (p:ℝ)^5
    (Specializes q r H (hValue H q) ∧ ‖hValue H q‖ = 1) ∧
    (Specializes q r F (q^2 * (hValue F q / q^2)) ∧ ‖hValue F q‖ = 1) ∧
    Specializes q r (C (-2) * ySeries F) (q^3 * ((-2) * hValue (ySeries F) q / q^3)) ∧
    Specializes q r (sSeries F) ((q * hValue (sSeries F) q) / q) := by
  intro F H r
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.out.two_le
  have hp1 : 1 ≤ (p:ℝ) := by linarith
  have hp3 : 1 ≤ (p:ℝ)^3 := one_le_pow₀ hp1
  have h23 : (p:ℝ)^2 ≤ (p:ℝ)^3 := pow_le_pow_right₀ hp1 (by decide)
  obtain ⟨hxu,_,hbu⟩ := translateJet_bounds p jet (hx.trans h23)
    ((hy.trans h23).trans (le_self_pow₀ hp3 (by decide : (2:ℕ) ≠ 0)))
    (hb.trans h23) (hg.trans (le_self_pow₀ hp3 (by decide : (3:ℕ) ≠ 0))) hu hv
  obtain ⟨hf,_,hy',hs,_,_,hc⟩ := longUnits p A T a₁ b₂ hA ha ht ha₁ ht₁ hb₂
  have hH := (kernel_unit p _ _ _ hxu hbu hc).specializes hp2 hq
  have hF := (hf.mono hp1 (le_self_pow₀ hp1 (by decide : (5:ℕ) ≠ 0))).specializes hp2 hq
  have h25 : (p:ℝ)^2 ≤ (p:ℝ)^5 := pow_le_pow_right₀ hp1 (by decide)
  have hY := (hy'.mono (one_le_pow₀ hp1) h25).specializes hp2 hq
  have hS := (hs.mono (one_le_pow₀ hp1) h25).specializes hp2 hq
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 hn),mul_div_cancel₀ _ (pow_ne_zero 3 hn),
    mul_div_cancel_left₀ _ hn]
  exact ⟨hH,hF,(Specializes.const hY.1.1 hY.1.2.1 (-2)).mul hY.1,hS.1⟩

end Q484.HeightDisk
