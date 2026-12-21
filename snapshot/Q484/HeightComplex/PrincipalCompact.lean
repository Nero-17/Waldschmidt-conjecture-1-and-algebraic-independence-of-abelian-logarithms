import Q484.HeightComplex.PrincipalMode

noncomputable section
namespace Q484.Height.FW
open ComplexFactor MarkedProjection Q484.CompareFull Q484.HeightComplex
set_option maxHeartbeats 1400000
variable {I : Type} {K : I → Type} [∀ i, Fintype (K i)]
    (E : EllipticChart K) (i : I) {P : Periods} {S : Finset ℂ}

theorem off_away {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : away P S r z) :
    ∀ u ∈ S, ∀ k, z - u ≠ period P k :=
  fun u hu k => sub_ne_zero.mp (norm_pos_iff.mp (hr.trans_le (hz u hu k)))

theorem compactBounds {Λ η : ℤ × ℤ →+ ℂ} (hs : SigmaPeriods E.S Λ η)
    (hzero : ∀ z, E.S z = 0 → ∃ k, z = period P k)
    (h₀ : 0 ∈ S) (hm : ∀ j, -E.q i j ∈ S) (D : Set ℂ) (hD : IsCompact D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ D, ∀ r : ℝ, 0 < r → r ≤ 1 → away P S r z →
      ‖z‖ ≤ C/r ∧ ‖E.ζ z‖ ≤ C/r ∧
      ∀ j, ‖E.sigmaRatio i z j‖ ≤ C/r ∧ ‖(E.sigmaRatio i z j)⁻¹‖ ≤ C/r := by
  obtain ⟨a,ha⟩ := hD.exists_bound_of_continuousOn (continuous_id.continuousOn :
    ContinuousOn (fun z : ℂ => z) D)
  obtain ⟨b,hb,hb'⟩ := chart_simple_quotient D hD (deriv E.S) E.S
    (continuous_iff_continuousAt.mpr fun z => (E.hd.analyticAt z).deriv.continuousAt)
    E.hd (fun z _ => hs.simple z)
  choose c hc hc' using fun j => chart_sigma_quotients hs D hD (E.q i j) (E.s i j)
  let C := |a| + b + ∑ j, c j
  have hsum : 0 ≤ ∑ j, c j := Finset.sum_nonneg fun j _ => hc j
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro z hz r hr hr' hdist
  have hσ : ∀ u ∈ {x | E.S x = 0}, r ≤ ‖z - u‖ := by
    intro u hu
    obtain ⟨k,rfl⟩ := hzero u hu
    simpa using hdist 0 h₀ k
  refine ⟨(ha z hz).trans ((show a ≤ C by unfold C; linarith [le_abs_self a]).trans
    (le_div_iff₀ hr |>.mpr (mul_le_of_le_one_right hC hr'))), ?_, ?_⟩
  · rw [← E.hlog z (off_sigma E i hzero h₀ hm z (off_away hr hdist)).1]
    exact (hb' z hz r hr hr' hσ).trans
      (div_le_div_of_nonneg_right (by unfold C; linarith [abs_nonneg a]) hr.le)
  · intro j
    have hσ' : ∀ u ∈ {x | E.S (x + E.q i j) = 0}, r ≤ ‖z - u‖ := by
      intro u hu
      obtain ⟨k,hk⟩ := hzero _ hu
      have e := hdist _ (hm j) k
      rwa [← hk, show z - -E.q i j - (u + E.q i j) = z - u by ring] at e
    have hle : c j / r ≤ C / r := by
      apply div_le_div_of_nonneg_right _ hr.le
      have hj : c j ≤ ∑ l, c l :=
        Finset.single_le_sum (fun l _ => hc l) (Finset.mem_univ j)
      unfold C
      linarith [abs_nonneg a]
    obtain ⟨_,hu,hv⟩ := hc' j z hz r hr hr' hσ hσ'
    simpa only [EllipticChart.sigmaRatio, mul_div_assoc] using
      And.intro (hu.trans hle) (hv.trans hle)

theorem frequencyBounds {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    (e : AnalyticIndex K ≃ Fin d) {m : ℕ} (w : BoundedFrequency d m) :
    let C := modeCost M + ∑ j, ‖E.q i j‖
    ‖modeA M w e i‖ ≤ C*m ∧
    ‖adjustedB (modeB M w e i) (modeH w e i) (E.q i)‖ ≤ C*m ∧
    ∀ j, |(modeH w e i j : ℝ)| ≤ m := by
  intro C
  have hh (j : K i) : |(modeH w e i j : ℝ)| ≤ m := by
    exact_mod_cast (show |modeH w e i j| ≤ (m : ℤ) by
      rw [← Int.natCast_natAbs, modeH, Int.natAbs_neg]
      exact_mod_cast w.property (e (some (.inr ⟨i,j⟩))))
  refine ⟨(modeCoeff_bound M w _).trans ?_, ?_, hh⟩
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (Nat.cast_nonneg _)
  · unfold adjustedB
    refine (norm_add_le _ _).trans ?_
    unfold C
    rw [add_mul, Finset.sum_mul, mul_comm (modeCost M)]
    refine add_le_add (modeCoeff_bound M w _) ((norm_sum_le _ _).trans ?_)
    apply Finset.sum_le_sum
    intro j _
    rw [norm_mul, Complex.norm_intCast, mul_comm]
    exact mul_le_mul_of_nonneg_left (hh j) (norm_nonneg _)

end Q484.Height.FW
