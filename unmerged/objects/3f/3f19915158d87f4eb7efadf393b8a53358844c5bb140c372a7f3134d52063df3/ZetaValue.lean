import Q484.HeightDisk.LongPoint
import Q484.HeightDisk.ValueScale
import Q484.HeightDisk.ZetaSeries

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K]

noncomputable def longL (E : WeierstrassCurve K) (W T : PowerSeries K) (q : K) :=
  q⁻¹ + hValue (derivative (sigmaLog (longX W⁻¹ T E.b₂))) q

variable [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem zetaValue (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (a : K) (ha : ‖a‖ ≤ ((p:ℝ)^6)⁻¹) (hne : a ≠ 0) :
    scaledZeta (longX W⁻¹ T E.b₂) a ∈ valueRing (1 : K) ∧
    hValue (scaledZeta (longX W⁻¹ T E.b₂) a) 1 = longL E W T a := by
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
  have hz : zetaSeries F ∈ valueRing a :=
    (valueRing a).add_mem (valueRing a).one_mem ((valueRing a).mul_mem (X_mem_valueRing a) hd)
  have hv : hValue (zetaSeries F) a = 1 + a * hValue (derivative (sigmaLog F)) a := by
    change valueHom a (1 + (⟨X,X_mem_valueRing a⟩ : valueRing a) *
      ⟨derivative (sigmaLog F),hd⟩) = _
    rw [map_add,map_one,map_mul,valueHom_X]
    rfl
  refine ⟨(valueRing (1:K)).mul_mem (C_mem_valueRing 1 a⁻¹) (rescale_mem_valueRing hz), ?_⟩
  change valueHom (1:K) ((⟨C a⁻¹,C_mem_valueRing 1 a⁻¹⟩ : valueRing (1:K)) *
    ⟨rescale a (zetaSeries F),rescale_mem_valueRing hz⟩) =
    a⁻¹ + hValue (derivative (sigmaLog F)) a
  rw [map_mul,valueHom_C,valueHom_rescale hz,hv,mul_add,mul_one,inv_mul_cancel_left₀ hne]

#print axioms zetaValue
end Q484.HeightDisk

