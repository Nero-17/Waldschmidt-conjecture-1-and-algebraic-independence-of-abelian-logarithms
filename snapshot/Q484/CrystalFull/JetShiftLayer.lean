import Q484.CrystalFull.JetShiftMon

namespace Q484.CrystalFull

noncomputable def jetShiftDegrees (σ : Type*) [Fintype σ] (D : ℕ) : Finset (σ →₀ ℕ) :=
  (show {d : σ →₀ ℕ | d.degree = D}.Finite from
    (Finsupp.finite_of_degree_lt (σ := σ) (D+1)).subset (by
      intro d hd
      change d.degree = D at hd
      change d.degree < D+1
      omega)).toFinset

variable {σ K : Type*} [Fintype σ] [NormedField K] [IsUltrametricDist K]

@[simp] theorem mem_jetShiftDegrees {d : σ →₀ ℕ} {D : ℕ} :
    d ∈ jetShiftDegrees σ D ↔ d.degree = D := by
  simp [jetShiftDegrees]

noncomputable def jetShiftLayer (P : MvPowerSeries σ K) (a b : σ → K) (D n : ℕ) : K :=
  ∑ d ∈ jetShiftDegrees σ D, MvPowerSeries.coeff d P * PowerSeries.coeff n (jetShiftMon a b d)

theorem jetShiftLayer_bound (P : MvPowerSeries σ K) (a b : σ → K) {q r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ i, ‖a i‖ ≤ r) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hP : ∀ d, ‖MvPowerSeries.coeff d P‖ ≤ q*((d.degree:ℝ)+1)) (D n : ℕ) :
    ‖jetShiftLayer P a b D n‖ ≤ q*((D:ℝ)+1)*(if n ≤ D then r^(D-n) else 0) := by
  have hq : 0 ≤ q := by simpa using (norm_nonneg _).trans (hP 0)
  unfold jetShiftLayer
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by split <;> positivity)
  intro d hd
  rw [norm_mul, ← mem_jetShiftDegrees.mp hd]
  exact mul_le_mul (hP d) (jetShiftMon_bound a b hr ha hb d n) (norm_nonneg _) (by positivity)

end Q484.CrystalFull
