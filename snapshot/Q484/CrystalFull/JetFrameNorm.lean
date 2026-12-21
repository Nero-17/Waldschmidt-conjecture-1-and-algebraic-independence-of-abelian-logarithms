import Q484.CrystalFull.JetTransportFrame

namespace Q484.CrystalFull
open MvPowerSeries
variable {I σ F K : Type*} [Field F] [NormedField K]

noncomputable def jetGaussNorm (φ : F →+* K) (f : MvPolynomial I F) : ℝ := by
  classical
  exact (insert 0 f.support).sup' (Finset.insert_nonempty _ _) (fun i => ‖φ (f.coeff i)‖)

theorem jetGaussNorm_coeff (φ : F →+* K) (f : MvPolynomial I F) (i : I →₀ ℕ) :
    ‖φ (f.coeff i)‖ ≤ jetGaussNorm φ f := by
  classical
  have h (j : I →₀ ℕ) (hj : j ∈ insert 0 f.support) :
      ‖φ (f.coeff j)‖ ≤ jetGaussNorm φ f :=
    Finset.le_sup' (fun d => ‖φ (f.coeff d)‖) hj
  by_cases hi : f.coeff i = 0
  · rw [hi,map_zero,norm_zero]
    exact (norm_nonneg _).trans (h 0 (Finset.mem_insert_self _ _))
  exact h i (Finset.mem_insert_of_mem (MvPolynomial.mem_support_iff.mpr hi))

theorem jetTransport_constant {A δ p : ℝ} (ha : 1 ≤ A) (hd : 0 < δ) (hp : 1 < p) :
    ∃ C : ℕ, ∀ d J : ℕ, A^d / δ^J ≤ p^(C*(d+J+1)) := by
  obtain ⟨C,hC⟩ := pow_unbounded_of_one_lt (max A δ⁻¹) hp
  refine ⟨C,fun d J => ?_⟩
  rw [div_eq_mul_inv,← inv_pow,pow_mul]
  have h₁ := (le_max_left _ _).trans hC.le
  have h₂ := (le_max_right _ _).trans hC.le
  calc
    _ ≤ (p^C)^d * (p^C)^J := mul_le_mul (pow_le_pow_left₀ (by linarith : 0 ≤ A) h₁ d)
      (pow_le_pow_left₀ (by positivity) h₂ J) (by positivity) (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (ha.trans h₁) (by omega)

theorem jetOrder_some (d : σ →₀ ℕ) : (d.mapDomain some).degree = d.degree := by
  classical
  induction d using Finsupp.induction with
  | zero => simp
  | single_add i n d _ _ ih =>
    rw [Finsupp.mapDomain_add,Finsupp.mapDomain_single,map_add,map_add,
      Finsupp.degree_single,Finsupp.degree_single,ih]

end Q484.CrystalFull
