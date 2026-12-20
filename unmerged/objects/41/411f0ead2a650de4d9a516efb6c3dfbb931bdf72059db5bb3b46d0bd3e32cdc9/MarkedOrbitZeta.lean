import Q484.HeightDisk.ZetaValue
import Q484.Height.BernardiDisc
namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid Q484.Height Q484.Signed
set_option maxHeartbeats 1800000
variable {K : Type} [NormedField K]
variable [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem markedOrbitZeta (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (a : K) (ha : ‖a‖ ≤ ((p:ℝ)^6)⁻¹) (hne : a ≠ 0)
    (short : PowerSeries K) (hX : longX W⁻¹ T E.b₂ = 1 + X^2 * short)
    (hneS : bernardiSum short a ≠ 0) :
    (∑' n : ℕ, coeff n (derivative (bernardiSeries short)) * a^n) /
      bernardiSum short a = longL E W T a := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : 0 < (p:ℝ) := zero_lt_one.trans hp1
  obtain ⟨ha0,hA,ht,ha1,ht1,hb,_⟩ := modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow
  have hs := (longUnits p W⁻¹ T E.a₁ E.b₂ ha0 hA ht ha1 ht1 hb).2.2.2.2.1
  let F := longX W⁻¹ T E.b₂
  have hr : (p:ℝ)^2 * ‖a‖ < 1 := by
    calc
      _ ≤ (p:ℝ)^2 * ((p:ℝ)^6)⁻¹ := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = ((p:ℝ)^4)⁻¹ := by field_simp
      _ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp1 (by decide))
  have hd : derivative (sigmaLog F) ∈ valueRing a := by
    refine hValue_summable (A := (p:ℝ)^2) (B := (p:ℝ)^2)
      (P := derivative (sigmaLog F)) ?_ (by positivity) hr
    intro n
    rw [coeff_derivative, norm_mul]
    have hn : ‖(n : K) + 1‖ ≤ 1 := by
      simpa using IsUltrametricDist.norm_natCast_le_one K (n+1)
    exact (mul_le_of_le_one_right (norm_nonneg _) hn).trans
      (by simpa only [pow_succ',Nat.cast_add_one] using hs (n+1))

  have heq : bernardiPrimitive (bernardiPrimitive (-short)) = sigmaLog F := by
    ext n
    match n with
    | 0 => simp [coeff_zero_eq_constantCoeff, sigmaLog_constantCoeff]
    | 1 => simp [sigmaLog_linear, bernardiPrimitive]
    | n+2 =>
      rw [sigmaLog_coeff, show F = 1 + X^2 * short from hX]
      simp [bernardiPrimitive, coeff_X_pow_mul', coeff_one, div_div_eq_mul_div]
      ring
  have hS : bernardiSeries short = X * sigmaSeries F := by
    rw [bernardiSeries, heq]; rfl
  have hder : derivative (bernardiSeries short) =
      sigmaSeries F + X * (sigmaSeries F * derivative (sigmaLog F)) := by
    rw [hS, Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul, one_mul]
    unfold sigmaSeries hExpSeries
    rw [derivative_subst (HasSubst.of_constantCoeff_zero' (sigmaLog_constantCoeff F)),
      derivative_exp]
    ring
  have he : sigmaSeries F ∈ valueRing a := by
    have hbnd := (longUnits p W⁻¹ T E.a₁ E.b₂ ha0 hA ht ha1 ht1 hb).2.2.2.2.2.1
    refine hValue_summable (A := (p:ℝ)^3) (B := 1) (P := sigmaSeries F)
      (fun n => by rw [one_mul]; exact hbnd.2 n) (by positivity) ?_
    calc
      _ ≤ (p:ℝ)^3 * ((p:ℝ)^6)⁻¹ := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = ((p:ℝ)^3)⁻¹ := by field_simp
      _ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp1 (by decide))
  have hv : bernardiSum short a = a * hValue (sigmaSeries F) a := by
    unfold bernardiSum
    rw [hS]
    change valueHom a ((⟨X,X_mem_valueRing a⟩ : valueRing a) * ⟨sigmaSeries F,he⟩) = _
    rw [map_mul, valueHom_X]
    rfl
  rw [div_eq_iff hneS, hv, hder]
  change valueHom a ((⟨sigmaSeries F,he⟩ : valueRing a) + ⟨X,X_mem_valueRing a⟩ *
    (⟨sigmaSeries F,he⟩ * ⟨derivative (sigmaLog F),hd⟩)) = _
  rw [map_add, map_mul, map_mul, valueHom_X]
  change hValue (sigmaSeries F) a + a * (hValue (sigmaSeries F) a *
    hValue (derivative (sigmaLog F)) a) = (a⁻¹ + hValue (derivative (sigmaLog F)) a) * _
  field_simp
  <;> ring

#print axioms markedOrbitZeta
end Q484.HeightDisk
