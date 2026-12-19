import Q484.HeightDisk.LongPoint
import Q484.HeightDisk.AffineDerivative
import Q484.HeightDisk.ValueDerivative

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem value_ySeries {p : ℝ} {P : PowerSeries K} (h : UnitBound (p^2) P)
    (hp : 1 < p) {q : K} (hq : ‖q‖ ≤ (p^6)⁻¹) :
    hValue (ySeries P) q = hValue P q - q * hValue (derivative P) q / 2 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hr : p^2 * ‖q‖ < 1 := by
    calc
      _ ≤ p^2 * (p^6)⁻¹ := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = (p^4)⁻¹ := by field_simp
      _ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp (by decide))
  have hd : derivative P ∈ valueRing q := by
    refine hValue_summable (A := p^2) (B := p^2) (P := derivative P) ?_ (by positivity) hr
    intro n
    rw [coeff_derivative, norm_mul]
    have hn : ‖(n : K) + 1‖ ≤ 1 := by
      simpa using IsUltrametricDist.norm_natCast_le_one K (n+1)
    exact (mul_le_of_le_one_right (norm_nonneg _) hn).trans
      (by simpa only [pow_succ',Nat.cast_add_one] using h.2 (n+1))
  let F : valueRing q := ⟨P,h.mem_valueRing hp hq⟩
  let D : valueRing q := ⟨derivative P,hd⟩
  let Z : valueRing q := ⟨X,X_mem_valueRing q⟩
  let c : valueRing q := ⟨C (2:K)⁻¹,C_mem_valueRing q _⟩
  change valueHom q (F - Z * D * c) = valueHom q F - q * valueHom q D / 2
  have hZ : valueHom q Z = q := valueHom_X q
  have hc : valueHom q c = (2:K)⁻¹ := valueHom_C q _
  rw [map_sub,map_mul,map_mul,hZ,hc,div_eq_mul_inv]

theorem pointDerivative (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (q : K) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hne : q ≠ 0) :
    HasDerivAt (longPointX E W T)
      (2 * longPointY E W T q + E.a₁ * longPointX E W T q + E.a₃) q := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hs : (p:ℝ) ≤ (p:ℝ)^2 := le_self_pow₀ hp1.le (by decide)
  obtain ⟨ha0,ha,ht,ha1,ht1,hb,_⟩ := modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow
  have hf := (longUnits p W⁻¹ T E.a₁ E.b₂ ha0 ha ht ha1 ht1 hb).1.mono hp1.le hs
  exact affineDerivative_long hne (hf.hasDerivAt hp1 hq) E (value_ySeries hf hp1 hq)

#print axioms pointDerivative
end Q484.HeightDisk
