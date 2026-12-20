import Q484.CrystalFull.JetGauss
namespace Q484.CrystalFull
open MvPowerSeries

noncomputable def mixedJetRadius {σ : Type*} (ρ δ : ℝ) (hr : 0 < ρ) (hd : 0 < δ) :
    JetRadius (Option σ) where
  weight d := ρ^(d none) * δ^d.degree / δ^(d none)
  zero := by simp
  nonnegative d := by positivity
  add d e := by
    simp only [Finsupp.add_apply,map_add,pow_add]
    ring

theorem mixedJetWeight {σ : Type*} {ρ δ : ℝ} (hr : 0 < ρ) (hd : 0 < δ)
    (d : Option σ →₀ ℕ) (h : d none = 0) (n : ℕ) :
    (mixedJetRadius ρ δ hr hd).weight (d + Finsupp.single none n) = ρ^n * δ^d.degree := by
  classical
  simp only [mixedJetRadius,Finsupp.add_apply,h,Finsupp.single_eq_same,zero_add,map_add,
    Finsupp.degree_single,pow_add]
  field_simp

variable {σ K : Type*} [NormedField K] [IsUltrametricDist K]

theorem mixedJetTail {ρ δ : ℝ} (hr : 0 < ρ) (hd : 0 < δ)
    {M : ℝ} (f : MvPowerSeries (Option σ) K) (hf : (mixedJetRadius ρ δ hr hd).Bound f M)
    (d : Option σ →₀ ℕ) (h : d none = 0) (H : ℕ) (u : K) (hu : ‖u‖ < ρ) (z : K)
    (hz : HasSum (fun n : ℕ => coeff (d + Finsupp.single none n) f * u^n) z) :
    ‖z - ∑ n ∈ Finset.range (H+1), coeff (d + Finsupp.single none n) f * u^n‖ ≤
      M / δ^d.degree * (‖u‖ / ρ)^(H+1) := by
  rw [norm_sub_rev]
  apply Q484.Local.taylorGaussTail IsUltrametricDist.norm_add_le_max
    (fun n : ℕ => coeff (d + Finsupp.single none n) f) (fun n => u^n) id H
    (Finset.range (H+1)) (fun _ hn => Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    (div_nonneg hf.nonneg (by positivity)) (norm_nonneg u) hu _ (fun n => (norm_pow u n).le) hz
  intro n
  have ha := hf (d + Finsupp.single none n)
  rw [mixedJetWeight hr hd d h n,← mul_assoc] at ha
  exact (le_div_iff₀ (by positivity : 0 < δ^d.degree)).mpr ha

end Q484.CrystalFull

