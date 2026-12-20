import Q484.CrystalFull.JetGaussEval
import Q484.CrystalFull.JetMixed

namespace Q484.CrystalFull
open MvPowerSeries

variable {σ I K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem mixedJetSummable {ρ δ : ℝ} (hr : 0 < ρ) (hd : 0 < δ)
    {M : ℝ} (f : MvPowerSeries (Option σ) K) (hf : (mixedJetRadius ρ δ hr hd).Bound f M)
    (d : Option σ →₀ ℕ) (h : d none = 0) (u : K) (hu : ‖u‖ < ρ) :
    Summable (fun n : ℕ => coeff (d + Finsupp.single none n) f * u^n) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one
    (div_nonneg (norm_nonneg u) hr.le) ((div_lt_one hr).mpr hu)).mul_left (M / δ^d.degree)) ?_
  intro n
  rw [norm_mul,norm_pow,div_pow]
  have ha := hf (d + Finsupp.single none n)
  rw [mixedJetWeight hr hd d h n] at ha
  calc
    _ ≤ M / (ρ^n * δ^d.degree) * ‖u‖^n :=
      mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr ha) (by positivity)
    _ = _ := by ring

/-- The transport variable is the single index none, shared by every generator.
All jet coefficients of order at most J have one common error bound. -/
theorem jetPolynomialTail {ρ δ : ℝ} (hr : 0 < ρ) (hd : 0 < δ) (hd' : δ ≤ 1)
    (P : MvPolynomial I K) (g : I → MvPowerSeries (Option σ) K)
    {M A : ℝ} (hA : 1 ≤ A) (hp : ∀ i, ‖P.coeff i‖ ≤ M)
    (hg : ∀ i, (mixedJetRadius ρ δ hr hd).Bound (g i) A)
    (u : K) (hu : ‖u‖ < ρ) (J H : ℕ) (d : Option σ →₀ ℕ) (h : d none = 0)
    (hj : d.degree ≤ J) :
    let f := MvPolynomial.eval₂ C g P
    let a := fun n : ℕ => coeff (d + Finsupp.single none n) f * u^n
    ‖(∑' n, a n) - ∑ n ∈ Finset.range (H+1), a n‖ ≤
      M * A^P.totalDegree / δ^J * (‖u‖ / ρ)^(H+1) := by
  have hf := JetRadius.eval P g hA hp hg
  have hs := mixedJetSummable hr hd _ hf d h u hu
  apply (mixedJetTail hr hd _ hf d h H u hu _ hs.hasSum).trans
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hf.nonneg
    (by positivity) (pow_le_pow_of_le_one hd.le hd' hj)) (by positivity)

end Q484.CrystalFull
