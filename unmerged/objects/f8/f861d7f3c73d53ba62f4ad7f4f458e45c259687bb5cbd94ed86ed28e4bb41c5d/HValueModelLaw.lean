import Q484.HeightFull.HValueCommonLaw
import Q484.HeightDisk.ModelFrame
namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K L I : Type} [NormedField K] [CharZero K] [NormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2000000

theorem receive_H_model (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (f : K →+* ℂ) (g : K →+* L) (F : PowerSeries K)
    (E : WeierstrassCurve L) (W T : PowerSeries L)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (x y b : I → K) (g₂ : K) (q : L)
    (hx : ∀ i, ‖g (x i)‖ ≤ (p:ℝ)^2) (hy : ∀ i, ‖g (y i)‖ ≤ (p:ℝ)^2)
    (hb : ∀ i, ‖g (b i)‖ ≤ (p:ℝ)^2) (hg : ‖g g₂ / 2‖ ≤ (p:ℝ)^3)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0)
    (hF : PowerSeries.map g F = longX W⁻¹ T E.b₂) :
    let F' := longX W⁻¹ T E.b₂
    ReceiveLaw f g (fun i => initialH F (x i) (y i) (b i) g₂)
      (sSeries F) F (C (-2) * ySeries F)
      (fun i => hValue (initialH F' (g (x i)) (g (y i)) (g (b i)) (g g₂)) q)
      (q * hValue (sSeries F') q) (hValue F' q / q^2) ((-2) * hValue (ySeries F') q / q^3) p := by
  obtain ⟨ha0,ha,ht,ha1,ht1,hb₂,_⟩ := modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow
  exact receive_H_common p f g F W⁻¹ T E.a₁ E.b₂ ha0 ha ht ha1 ht1 hb₂
    x y b g₂ q hx hy hb hg hq hn hF

theorem receive_H_model_g₂ (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (f : K →+* ℂ) (g : K →+* L) (F : PowerSeries K)
    (E : WeierstrassCurve L) (W T : PowerSeries L)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (x y b : I → K) (g₂ : K) (q : L)
    (hx : ∀ i, ‖g (x i)‖ ≤ (p:ℝ)^2) (hy : ∀ i, ‖g (y i)‖ ≤ (p:ℝ)^2)
    (hb : ∀ i, ‖g (b i)‖ ≤ (p:ℝ)^2) (hg : g g₂ = E.b₂^2 / 12 - 2 * E.b₄)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0)
    (hF : PowerSeries.map g F = longX W⁻¹ T E.b₂) :
    let F' := longX W⁻¹ T E.b₂
    ReceiveLaw f g (fun i => initialH F (x i) (y i) (b i) g₂)
      (sSeries F) F (C (-2) * ySeries F)
      (fun i => hValue (initialH F' (g (x i)) (g (y i)) (g (b i)) (g g₂)) q)
      (q * hValue (sSeries F') q) (hValue F' q / q^2) ((-2) * hValue (ySeries F') q / q^3) p := by
  obtain ⟨ha0,ha,ht,ha1,ht1,hb₂,hb₄⟩ := modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow
  refine receive_H_common p f g F W⁻¹ T E.a₁ E.b₂ ha0 ha ht ha1 ht1 hb₂
    x y b g₂ q hx hy hb ?_ hq hn hF
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
  have hsq : ‖E.b₂ ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb₂
  have h2' : ‖(2 : L)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one L 2
  rw [hg,div_eq_mul_inv _ (2 : L),norm_mul,pow_succ (p:ℝ) 2]
  refine mul_le_mul ?_ (disk_inv_two p) (norm_nonneg _) (by positivity)
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_b₂_div_twelve p _ hsq) ?_)
  rw [norm_neg,norm_mul]
  exact ((mul_le_of_le_one_left (norm_nonneg _) h2').trans hb₄).trans (one_le_pow₀ hp1)

end Q484.HeightDisk
