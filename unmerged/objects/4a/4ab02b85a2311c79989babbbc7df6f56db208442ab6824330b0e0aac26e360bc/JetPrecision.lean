import Q484.CrystalFull.JetPolynomialTail
import Q484.Local.Monomial
namespace Q484.CrystalFull
open MvPowerSeries

theorem transportJetBudget {δ M A B L : ℝ} {d D J : ℕ} (hd : 0 < δ) (hm : 0 ≤ M)
    (ha : 1 ≤ A) (hc : M ≤ (2:ℝ)^B) (hg : A ≤ (2:ℝ)^L)
    (hj : δ⁻¹ ≤ (2:ℝ)^L) (hdeg : d ≤ D) :
    M * A^d / δ^J ≤ (2:ℝ)^(B+L*((D:ℝ)+J)) := by
  have h2 : (0:ℝ) < 2 := by norm_num
  rw [div_eq_mul_inv,← inv_pow,Real.rpow_add h2,mul_add,Real.rpow_add h2,
    Real.rpow_mul_natCast h2.le,Real.rpow_mul_natCast h2.le,← mul_assoc]
  exact mul_le_mul (mul_le_mul hc ((pow_le_pow_right₀ ha hdeg).trans
    (pow_le_pow_left₀ (zero_le_one.trans ha) hg D)) (by positivity) (by positivity))
    (pow_le_pow_left₀ (by positivity) hj J) (by positivity) (by positivity)

variable {σ I K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem transportJetPrecision {ρ δ : ℝ} (hr : 0 < ρ) (hd : 0 < δ) (hd' : δ ≤ 1)
    (P : MvPolynomial I K) (g : I → MvPowerSeries (Option σ) K)
    {B L c precision : ℝ} (hl : 0 ≤ L) (hc : 0 < c)
    (hp : ∀ i, ‖P.coeff i‖ ≤ (2:ℝ)^B)
    (hg : ∀ i, (mixedJetRadius ρ δ hr hd).Bound (g i) ((2:ℝ)^L))
    (hδ : δ⁻¹ ≤ (2:ℝ)^L) (u : K) (hu : ‖u‖ < ρ) (hu' : ‖u‖ / ρ ≤ (2:ℝ)^(-c))
    (D J H : ℕ) (hdeg : P.totalDegree ≤ D)
    (order : ⌈(B + L*((D:ℝ)+J) + 40*precision)/c⌉₊ ≤ H)
    (d : Option σ →₀ ℕ) (h : d none = 0) (hj : d.degree ≤ J) :
    let f := MvPolynomial.eval₂ C g P
    let a := fun n : ℕ => coeff (d + Finsupp.single none n) f * u^n
    ‖(∑' n, a n) - ∑ n ∈ Finset.range (H+1), a n‖ ≤ (2:ℝ)^(-40*precision) := by
  have ha := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hl
  apply (jetPolynomialTail hr hd hd' P g ha hp hg u hu J H d h hj).trans
  apply Q484.Local.taylorPrecision (norm_nonneg u) hr
    (transportJetBudget hd (by positivity) ha (le_refl ((2:ℝ)^B)) le_rfl hδ hdeg) hu'
  rw [mul_comm c]
  apply (div_le_iff₀ hc).mp
  exact (Nat.le_ceil _).trans ((Nat.cast_le.mpr order).trans (le_add_of_nonneg_right zero_le_one))

end Q484.CrystalFull
