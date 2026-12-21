import Q484.HeightComplex.ChartSigma

namespace Q484.HeightComplex
open Q484.Height

theorem chart_family_growth {σ : ℂ → ℂ} {Λ η : ℤ × ℤ →+ ℂ} (H : SigmaPeriods σ Λ η)
    {J : Type} [Fintype J] (K : Set ℂ) (hK : IsCompact K)
    (q s : J → ℂ) (hs : ∀ j, s j ≠ 0) (hq : ∀ j, σ (q j) ≠ 0) (D : ℝ) (hd : 0 ≤ D) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ K, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∀ p ∈ {a | σ a = 0}, ε ≤ ‖z-p‖) →
      (∀ j, ∀ p ∈ {a | σ (a+q j) = 0}, ε ≤ ‖z-p‖) →
      ∀ (m : ℝ), 0 ≤ m → ∀ (A B : ℂ) (h : J → ℤ), ‖A‖ ≤ D*m → ‖B‖ ≤ D*m →
        (∀ j, |(h j : ℝ)| ≤ m) →
        Real.log ‖Complex.exp (A*z + B*(deriv σ z / σ z)) *
          ∏ j, (s j * (σ (z+q j) / (σ z * σ (q j)))) ^ (-h j)‖ ≤ L*m/ε := by
  classical
  choose b hb hbound using fun j => chart_sigma_quotients H K hK (q j) (s j)
  obtain ⟨a,ha,hζ⟩ := chart_simple_quotient K hK (deriv σ) σ
    (continuous_iff_continuousAt.mpr fun p => (H.diff.analyticAt p).deriv.continuousAt)
    H.diff (fun p _ => H.simple p)
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  let C := D + a + |R| + ∑ j, b j
  have hsum : 0 ≤ ∑ j, b j := Finset.sum_nonneg (fun j _ => hb j)
  have hC : D ≤ C := by unfold C; linarith [abs_nonneg R]
  have hc := hd.trans hC
  refine ⟨2*C*C + (Finset.univ : Finset J).card*C, by positivity, ?_⟩
  intro z hz ε he he' h₀ h₁ m hm A B h ha' hb' hh
  have nz : σ z ≠ 0 := by
    intro e
    simpa using he.trans_le (h₀ z e)
  have nu (j : J) : σ (z+q j) ≠ 0 := by
    intro e
    simpa using he.trans_le (h₁ j z e)
  have hcz : ‖z‖ ≤ C/ε := by
    apply (le_div_iff₀ he).mpr
    refine (mul_le_of_le_one_right (norm_nonneg _) he').trans ((hR z hz).trans ?_)
    unfold C
    linarith [le_abs_self R]
  have ht : ‖deriv σ z / σ z‖ ≤ C/ε :=
    (hζ z hz ε he he' h₀).trans (div_le_div_of_nonneg_right
      (by unfold C; linarith [abs_nonneg R]) he.le)
  have bj (j : J) : b j / ε ≤ C / ε := by
    apply div_le_div_of_nonneg_right _ he.le
    have hx : b j ≤ ∑ i, b i := Finset.single_le_sum (f := b) (fun i _ => hb i)
      (Finset.mem_univ j)
    unfold C
    linarith [abs_nonneg R]
  exact chart_log_growth Finset.univ h
    (fun j => s j * (σ (z+q j) / (σ z * σ (q j)))) A B z (deriv σ z / σ z) C m ε hc hm he
    (ha'.trans (mul_le_mul_of_nonneg_right hC hm))
    (hb'.trans (mul_le_mul_of_nonneg_right hC hm)) hcz ht (fun j _ => hh j)
    (fun j _ => mul_ne_zero (hs j) (div_ne_zero (nu j) (mul_ne_zero nz (hq j))))
    (fun j _ => (hbound j z hz ε he he' h₀ (h₁ j)).2.1.trans (bj j))
    (fun j _ => (hbound j z hz ε he he' h₀ (h₁ j)).2.2.trans (bj j))

end Q484.HeightComplex
