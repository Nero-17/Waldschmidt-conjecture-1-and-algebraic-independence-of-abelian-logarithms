import Q484.CrystalFull.JetShiftLayer

namespace Q484.CrystalFull
open PowerSeries
variable {σ K : Type*} [NormedField K] [Fintype σ]
set_option maxHeartbeats 1200000

theorem jetShiftMon_add_general (a b : σ → K) (d e : σ →₀ ℕ) :
    jetShiftMon a b (d+e) = jetShiftMon a b d * jetShiftMon a b e := by
  classical
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem jetShift_coeff_X_mul (P : MvPowerSeries σ K) (i : σ) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.single i 1 + d) (MvPowerSeries.X i * P) =
      MvPowerSeries.coeff d P := by
  classical
  rw [MvPowerSeries.coeff_mul,Finset.sum_eq_single (Finsupp.single i 1,d)]
  · simp [MvPowerSeries.coeff_X]
  · rintro ⟨u,v⟩ huv hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    by_cases hu : u = Finsupp.single i 1
    · subst u
      exact (hne (Prod.ext rfl (add_left_cancel huv))).elim
    · simp [MvPowerSeries.coeff_X,hu]
  · simp

theorem jetShift_coeff_X_mul_out (P : MvPowerSeries σ K) (i : σ) (d : σ →₀ ℕ)
    (hd : ∀ v, Finsupp.single i 1 + v ≠ d) :
    MvPowerSeries.coeff d (MvPowerSeries.X i * P) = 0 := by
  classical
  rw [MvPowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨u,v⟩ huv
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
  have hu : u ≠ Finsupp.single i 1 := by
    intro h
    subst u
    exact hd v huv
  simp [MvPowerSeries.coeff_X,hu]

theorem jetShiftLayer_X_mul_degree_zero (P : MvPowerSeries σ K) (a b : σ → K)
    (i : σ) (n : ℕ) : jetShiftLayer (MvPowerSeries.X i * P) a b 0 n = 0 := by
  apply Finset.sum_eq_zero
  intro d hd
  rw [jetShift_coeff_X_mul_out,zero_mul]
  intro v hv
  subst d
  simp [Finsupp.degree_single] at hd

theorem jetShiftLayer_X_reindex (P : MvPowerSeries σ K) (a b : σ → K) (i : σ) (D n : ℕ) :
    jetShiftLayer (MvPowerSeries.X i * P) a b (D+1) n =
      ∑ d ∈ jetShiftDegrees σ D, MvPowerSeries.coeff d P *
        coeff n ((C (a i) + X * C (b i)) * jetShiftMon a b d) := by
  classical
  let f : (σ →₀ ℕ) → (σ →₀ ℕ) := fun d => Finsupp.single i 1 + d
  have hi : Function.Injective f := fun _ _ h => add_left_cancel h
  have hsub : (jetShiftDegrees σ D).image f ⊆ jetShiftDegrees σ (D+1) := by
    intro d hd
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hd
    rw [mem_jetShiftDegrees] at hv ⊢
    simp [f,Finsupp.degree_single,hv,add_comm]
  unfold jetShiftLayer
  rw [← Finset.sum_subset hsub,Finset.sum_image hi.injOn]
  · apply Finset.sum_congr rfl
    intro d _
    have h : jetShiftMon a b (Finsupp.single i 1) = C (a i) + X * C (b i) := by
      simp [jetShiftMon]
    unfold f
    rw [jetShift_coeff_X_mul,jetShiftMon_add_general,h]
  · intro d hd hn
    rw [jetShift_coeff_X_mul_out,zero_mul]
    intro v hv
    subst d
    apply hn
    refine Finset.mem_image.mpr ⟨v,?_,rfl⟩
    rw [mem_jetShiftDegrees] at hd ⊢
    rw [map_add,Finsupp.degree_single] at hd
    omega

theorem jetShiftLayer_X_mul_zero (P : MvPowerSeries σ K) (a b : σ → K) (i : σ) (D : ℕ) :
    jetShiftLayer (MvPowerSeries.X i * P) a b (D+1) 0 = a i * jetShiftLayer P a b D 0 := by
  rw [jetShiftLayer_X_reindex,jetShiftLayer,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp [coeff_zero_eq_constantCoeff,mul_left_comm]

theorem jetShiftLayer_X_mul_succ (P : MvPowerSeries σ K) (a b : σ → K) (i : σ) (D n : ℕ) :
    jetShiftLayer (MvPowerSeries.X i * P) a b (D+1) (n+1) =
      a i * jetShiftLayer P a b D (n+1) + b i * jetShiftLayer P a b D n := by
  rw [jetShiftLayer_X_reindex,jetShiftLayer,jetShiftLayer,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [add_mul,mul_assoc,map_add,coeff_C_mul,coeff_succ_X_mul,coeff_C_mul]
  ring

end Q484.CrystalFull
