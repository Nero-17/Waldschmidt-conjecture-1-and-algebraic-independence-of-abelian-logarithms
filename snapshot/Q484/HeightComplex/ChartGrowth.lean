import Q484.ChartFull.Frequency
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Q484.HeightComplex

open Filter Topology

theorem chart_simple_poles (K D : Set ℂ) (hK : IsCompact K) (f : ℂ → ℂ)
    (reg : ∀ p ∈ K, p ∉ D → ContinuousAt f p)
    (pole : ∀ p ∈ K, p ∈ D → ∃ g : ℂ → ℂ, ContinuousAt g p ∧
      ∀ᶠ z in 𝓝 p, z ≠ p → (z-p)*f z = g z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∀ p ∈ D, ε ≤ ‖z-p‖) → ‖f z‖ ≤ C / ε := by
  classical
  have localBound : ∀ p ∈ K, ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ z in 𝓝 p,
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (∀ a ∈ D, ε ≤ ‖z-a‖) → ‖f z‖ * ε ≤ c := by
    intro p hp
    by_cases hd : p ∈ D
    · obtain ⟨g,hg,he⟩ := pole p hp hd
      refine ⟨‖g p‖ + 1, by positivity, ?_⟩
      filter_upwards [he, hg.norm.eventually (gt_mem_nhds (lt_add_one ‖g p‖))] with z hz hb
      intro ε hε _ ha
      have hn : z ≠ p := sub_ne_zero.mp (norm_pos_iff.mp (hε.trans_le (ha p hd)))
      calc
        _ ≤ ‖f z‖ * ‖z-p‖ := mul_le_mul_of_nonneg_left (ha p hd) (norm_nonneg _)
        _ = ‖g z‖ := by rw [← hz hn, norm_mul, mul_comm]
        _ ≤ _ := le_of_lt hb
    · refine ⟨‖f p‖ + 1, by positivity, ?_⟩
      filter_upwards [(reg p hp hd).norm.eventually (gt_mem_nhds (lt_add_one ‖f p‖))] with z hz
      intro ε _ hε _
      exact (mul_le_of_le_one_right (norm_nonneg _) hε).trans (le_of_lt hz)
  choose c hc hl using localBound
  let U (p : ℂ) (hp : p ∈ K) := {z : ℂ | ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    (∀ a ∈ D, ε ≤ ‖z-a‖) → ‖f z‖ * ε ≤ c p hp}
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun p : K => interior (U p.val p.property)) (fun _ => isOpen_interior)
    (fun z hz => Set.mem_iUnion.mpr ⟨⟨z,hz⟩, mem_interior_iff_mem_nhds.mpr (hl z hz)⟩)
  refine ⟨∑ p ∈ s, c p.val p.property, Finset.sum_nonneg (fun p _ => hc _ _), ?_⟩
  intro z hz ε hε he ha
  obtain ⟨p,hp,hz'⟩ := Set.mem_iUnion₂.mp (hs hz)
  have hmem : z ∈ U p.val p.property := interior_subset hz'
  exact (le_div_iff₀ hε).mpr ((hmem ε hε he ha).trans
    (Finset.single_le_sum (f := fun p : K => c p.val p.property) (fun p _ => hc _ _) hp))

theorem chart_simple_quotient (K : Set ℂ) (hK : IsCompact K) (u v : ℂ → ℂ)
    (hu : Continuous u) (hv : Differentiable ℂ v)
    (hs : ∀ p ∈ K, v p = 0 → deriv v p ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∀ p ∈ {a | v a = 0}, ε ≤ ‖z-p‖) → ‖u z / v z‖ ≤ C / ε := by
  apply chart_simple_poles K {a | v a = 0} hK (fun z => u z / v z)
  · intro p _ hp
    exact hu.continuousAt.div hv.continuous.continuousAt hp
  intro p hp hzero
  change v p = 0 at hzero
  have hn : dslope v p p ≠ 0 := by simp [dslope, hs p hp hzero]
  refine ⟨fun z => u z / dslope v p z,
    hu.continuousAt.div ((hv.analyticAt p).dslope p).continuousAt hn, ?_⟩
  filter_upwards with z
  intro hz
  simp only [dslope, Function.update_of_ne hz, slope_def_module, hzero, sub_zero,
    smul_eq_mul, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem chart_log_unit {x : ℂ} {C : ℝ} (hu : ‖x‖ ≤ C) (hv : ‖x⁻¹‖ ≤ C) (hn : x ≠ 0) :
    |Real.log ‖x‖| ≤ C := by
  have one (y : ℂ) (hy : y ≠ 0) : Real.log ‖y‖ ≤ ‖y‖ :=
    (Real.log_le_sub_one_of_pos (norm_pos_iff.mpr hy)).trans (by linarith)
  rw [abs_le]
  have hi := (one _ (inv_ne_zero hn)).trans hv
  rw [norm_inv, Real.log_inv] at hi
  exact ⟨by linarith, (one _ hn).trans hu⟩

theorem chart_log_growth {J : Type} (S : Finset J) (h : J → ℤ) (f : J → ℂ)
    (A B z ζ : ℂ) (C m ε : ℝ) (hc : 0 ≤ C) (hm : 0 ≤ m) (he : 0 < ε)
    (ha : ‖A‖ ≤ C*m) (hb : ‖B‖ ≤ C*m) (hz : ‖z‖ ≤ C/ε) (ht : ‖ζ‖ ≤ C/ε)
    (hh : ∀ j ∈ S, |(h j : ℝ)| ≤ m)
    (hn : ∀ j ∈ S, f j ≠ 0)
    (hu : ∀ j ∈ S, ‖f j‖ ≤ C/ε) (hv : ∀ j ∈ S, ‖(f j)⁻¹‖ ≤ C/ε) :
    Real.log ‖Complex.exp (A*z + B*ζ) * ∏ j ∈ S, f j ^ (-h j)‖ ≤
      (2*C*C + S.card*C)*m/ε := by
  have hp : ∀ j ∈ S, ‖f j ^ (-h j)‖ ≠ 0 :=
    fun j hj => norm_ne_zero_iff.mpr (zpow_ne_zero _ (hn j hj))
  rw [norm_mul, norm_prod, Complex.norm_exp, Real.log_mul (Real.exp_pos _).ne'
    (Finset.prod_ne_zero_iff.mpr hp), Real.log_exp, Real.log_prod hp]
  have h₁ := (Complex.re_le_norm (A*z+B*ζ)).trans (norm_add_le _ _)
  rw [norm_mul, norm_mul] at h₁
  have h₂ : ∑ j ∈ S, Real.log ‖f j ^ (-h j)‖ ≤ ∑ _j ∈ S, m*(C/ε) := by
    refine Finset.sum_le_sum fun j hj => ?_
    rw [norm_zpow, Real.log_zpow, Int.cast_neg]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_neg]
    exact mul_le_mul (hh j hj) (chart_log_unit (hu j hj) (hv j hj) (hn j hj))
      (abs_nonneg _) hm
  refine (add_le_add (h₁.trans (add_le_add
    (mul_le_mul ha hz (norm_nonneg _) (by positivity))
    (mul_le_mul hb ht (norm_nonneg _) (by positivity)))) h₂).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

end Q484.HeightComplex
