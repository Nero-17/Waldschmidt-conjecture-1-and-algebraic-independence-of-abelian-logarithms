import Q484.HeightFull.HValueDiskChord
namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K L : Type} [NormedField K] [NormedField L]

theorem map_kernel_derivative (g : K →+* L) (x : ℕ → K) (b : K) :
    PowerSeries.map g (derivative (hJetKernel x b)) =
      derivative (hJetKernel (g ∘ x) (g b)) := by
  ext n
  cases n <;> simp [coeff_map,coeff_derivative,hJetKernel]

theorem map_sigma_derivative (g : K →+* L) (F : PowerSeries K) :
    PowerSeries.map g (derivative (sigmaLog F)) =
      derivative (sigmaLog (PowerSeries.map g F)) := by
  ext n
  simp only [coeff_map,coeff_derivative,sigmaLog,coeff_mk,map_mul,map_natCast]
  split <;> simp [coeff_map]

variable [CharZero K] [IsUltrametricDist K]
private theorem d_specializes {p : ℕ} [hp : Fact p.Prime] {q : K} {P : PowerSeries K}
    (h : ∀ n, ‖coeff n P‖ ≤ ((p:ℝ)^5)^n) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) :
    Specializes q ((p:ℝ)^5) (derivative P) (hValue (derivative P) q) := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 := zero_lt_one.trans hp1
  have he : (p:ℝ)^5 * ‖q‖ < 1 := by
    calc
      _ ≤ (p:ℝ)^5 * ((p:ℝ)^6)⁻¹ := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = (p:ℝ)⁻¹ := by field_simp
      _ < 1 := inv_lt_one_of_one_lt₀ hp1
  refine Specializes.of_bound (one_le_pow₀ hp1.le) he (A := (p:ℝ)^5) fun n => ?_
  rw [coeff_derivative,norm_mul]
  have hn : ‖(n:K)+1‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K (n+1)
  have t := h (n+1)
  rw [pow_succ'] at t
  first
  | exact (mul_le_of_le_one_right (norm_nonneg _) hn).trans t
  | exact (mul_le_of_le_one_left (norm_nonneg _) hn).trans t
  | simpa only [Nat.cast_add_one] using (mul_le_of_le_one_right (norm_nonneg _) hn).trans t

theorem sigma_derivative_specializes (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (F : PowerSeries K) (hF : ∀ n, ‖coeff n F‖ ≤ (p:ℝ)^n)
    {q : K} (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) :
    Specializes q ((p:ℝ)^5) (derivative (sigmaLog F)) (hValue (derivative (sigmaLog F)) q) := by
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_lt.le
  exact d_specializes (fun n => (sigmaLog_bound p F hF n).trans
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hp1 (by decide : 2 ≤ 5)) n)) hq

theorem kernel_derivative_specializes (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {x y b : ℕ → K} {g₂ q : K} (jet : HJet x y b g₂)
    (hx : ‖x 0‖ ≤ (p:ℝ)^3) (hy : ‖y 0‖ ≤ ((p:ℝ)^3)^2)
    (hb : ‖b 0‖ ≤ (p:ℝ)^3) (hg : ‖g₂ / 2‖ ≤ ((p:ℝ)^3)^3)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) :
    Specializes q ((p:ℝ)^5) (derivative (hJetKernel x (b 0))) (-jetShift b q 0) := by
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_lt.le
  have hp0 := zero_lt_one.trans_le hp1
  have h (n : ℕ) := hJetKernel_bound jet (one_le_pow₀ hp1) hx hy hb hg
    (inv_pos.mpr hp0) (inv_le_one_of_one_le₀ hp1) (hJet_factorial p K) n
  have he : (p:ℝ)^3 / (p:ℝ)⁻¹ ≤ (p:ℝ)^5 := by
    rw [div_inv_eq_mul,← pow_succ]
    exact pow_le_pow_right₀ hp1 (by decide)
  have hd := d_specializes (P := hJetKernel x (b 0)) (fun n =>
    (h n).trans (pow_le_pow_left₀ (by positivity) he n)) hq
  refine ⟨hd.1,hd.2.1,hd.2.2.1,?_⟩
  unfold hValue jetShift
  rw [← tsum_neg]
  apply tsum_congr
  intro n
  rw [coeff_derivative,hJetKernel,coeff_mk,zero_add]
  cases n with
  | zero => simp
  | succ m =>
    rw [jet.db]
    have hn : ((m+1+1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m+1)
    have hf : ((m+1).factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m+1)
    change -(x m / ((m+1+1).factorial : K)) * (((m+1:ℕ):K)+1) * q^(m+1) = _
    rw [Nat.factorial_succ (m+1), Nat.cast_mul]
    simp only [Nat.cast_add_one] at hn ⊢
    field_simp
    <;> ring
#print axioms kernel_derivative_specializes
#print axioms sigma_derivative_specializes
end Q484.HeightDisk


