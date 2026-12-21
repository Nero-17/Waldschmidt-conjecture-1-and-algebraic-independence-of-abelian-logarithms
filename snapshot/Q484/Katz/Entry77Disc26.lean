import Mathlib

open Filter Topology

namespace Q484.Katz

noncomputable section

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

def entry77AffineCurve (W C : WeierstrassCurve K) (t₀ t : K) :
    WeierstrassCurve K where
  a₁ := W.a₁ + C.a₁ * (t - t₀)
  a₂ := W.a₂ + C.a₂ * (t - t₀)
  a₃ := W.a₃ + C.a₃ * (t - t₀)
  a₄ := W.a₄ + C.a₄ * (t - t₀)
  a₆ := W.a₆ + C.a₆ * (t - t₀)

theorem entry77AffineCurve_center (W C : WeierstrassCurve K) (t₀ : K) :
    entry77AffineCurve W C t₀ t₀ = W := by
  cases W
  simp [entry77AffineCurve]

private theorem entry77Disc26_close {f : K → K} {t₀ : K}
    (hf : Continuous f) :
    ∀ᶠ t in 𝓝 t₀, ‖f t - f t₀‖ < 1 := by
  have h : ∀ᶠ t in 𝓝 t₀, f t ∈ Metric.ball (f t₀) 1 :=
    hf.continuousAt.eventually (Metric.ball_mem_nhds _ zero_lt_one)
  simpa only [Metric.mem_ball, dist_eq_norm] using h

private theorem entry77Disc26_integral {x y : K}
    (h : ‖x - y‖ < 1) (hy : ‖y‖ ≤ 1) : ‖x‖ ≤ 1 := by
  have hu := IsUltrametricDist.dist_triangle_max x y (0 : K)
  rw [dist_zero_right, dist_zero_right, dist_eq_norm] at hu
  exact hu.trans (max_le h.le hy)

private theorem entry77Disc26_unit {x y : K}
    (h : ‖x - y‖ < 1) (hy : ‖y‖ = 1) : ‖x‖ = 1 := by
  refine le_antisymm (entry77Disc26_integral h hy.le) ?_
  have hu := IsUltrametricDist.dist_triangle_max y x (0 : K)
  rw [dist_zero_right, dist_zero_right, dist_comm y x, dist_eq_norm, hy] at hu
  exact (le_max_iff.mp hu).resolve_left (not_le.mpr h)

theorem entry77Disc26 (W C : WeierstrassCurve K) (t₀ : K)
    (R : ℝ) (hR : 0 < R)
    (h₁ : ‖W.a₁‖ ≤ 1) (h₂ : ‖W.a₂‖ ≤ 1)
    (h₃ : ‖W.a₃‖ ≤ 1) (h₄ : ‖W.a₄‖ ≤ 1)
    (h₆ : ‖W.a₆‖ ≤ 1) (hΔ : ‖W.Δ‖ = 1) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∀ t : K, ‖t - t₀‖ < r →
      let V := entry77AffineCurve W C t₀ t
      ‖V.a₁ - W.a₁‖ < 1 ∧ ‖V.a₂ - W.a₂‖ < 1 ∧
      ‖V.a₃ - W.a₃‖ < 1 ∧ ‖V.a₄ - W.a₄‖ < 1 ∧
      ‖V.a₆ - W.a₆‖ < 1 ∧ ‖V.Δ - W.Δ‖ < 1 ∧
      ‖V.a₁‖ ≤ 1 ∧ ‖V.a₂‖ ≤ 1 ∧ ‖V.a₃‖ ≤ 1 ∧
      ‖V.a₄‖ ≤ 1 ∧ ‖V.a₆‖ ≤ 1 ∧ ‖V.Δ‖ = 1 := by
  have c₁ : Continuous (fun t => (entry77AffineCurve W C t₀ t).a₁) := by
    simp only [entry77AffineCurve]
    fun_prop
  have c₂ : Continuous (fun t => (entry77AffineCurve W C t₀ t).a₂) := by
    simp only [entry77AffineCurve]
    fun_prop
  have c₃ : Continuous (fun t => (entry77AffineCurve W C t₀ t).a₃) := by
    simp only [entry77AffineCurve]
    fun_prop
  have c₄ : Continuous (fun t => (entry77AffineCurve W C t₀ t).a₄) := by
    simp only [entry77AffineCurve]
    fun_prop
  have c₆ : Continuous (fun t => (entry77AffineCurve W C t₀ t).a₆) := by
    simp only [entry77AffineCurve]
    fun_prop
  have cΔ : Continuous (fun t => (entry77AffineCurve W C t₀ t).Δ) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
      entry77AffineCurve]
    fun_prop
  have hall : ∀ᶠ t in 𝓝 t₀,
      let V := entry77AffineCurve W C t₀ t
      ‖V.a₁ - W.a₁‖ < 1 ∧ ‖V.a₂ - W.a₂‖ < 1 ∧
      ‖V.a₃ - W.a₃‖ < 1 ∧ ‖V.a₄ - W.a₄‖ < 1 ∧
      ‖V.a₆ - W.a₆‖ < 1 ∧ ‖V.Δ - W.Δ‖ < 1 := by
    filter_upwards [entry77Disc26_close (t₀ := t₀) c₁,
      entry77Disc26_close (t₀ := t₀) c₂,
      entry77Disc26_close (t₀ := t₀) c₃,
      entry77Disc26_close (t₀ := t₀) c₄,
      entry77Disc26_close (t₀ := t₀) c₆,
      entry77Disc26_close (t₀ := t₀) cΔ] with t e₁ e₂ e₃ e₄ e₆ eΔ
    simp only [entry77AffineCurve_center] at e₁ e₂ e₃ e₄ e₆ eΔ
    exact ⟨e₁, e₂, e₃, e₄, e₆, eΔ⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨min δ R, lt_min hδ hR, min_le_right _ _, ?_⟩
  intro t ht
  have ht' : t ∈ Metric.ball t₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_lt_of_le ht (min_le_left _ _)
  obtain ⟨e₁, e₂, e₃, e₄, e₆, eΔ⟩ := hball ht'
  exact ⟨e₁, e₂, e₃, e₄, e₆, eΔ,
    entry77Disc26_integral e₁ h₁, entry77Disc26_integral e₂ h₂,
    entry77Disc26_integral e₃ h₃, entry77Disc26_integral e₄ h₄,
    entry77Disc26_integral e₆ h₆, entry77Disc26_unit eΔ hΔ⟩

theorem entry77Disc26_nonzero (W C : WeierstrassCurve K) (t₀ : K)
    (R : ℝ) (hR : 0 < R)
    (h₁ : ‖W.a₁‖ ≤ 1) (h₂ : ‖W.a₂‖ ≤ 1)
    (h₃ : ‖W.a₃‖ ≤ 1) (h₄ : ‖W.a₄‖ ≤ 1)
    (h₆ : ‖W.a₆‖ ≤ 1) (hΔ : ‖W.Δ‖ = 1)
    (hD : 2 * t₀ * (t₀ - 1) ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∀ t : K, ‖t - t₀‖ < r →
      let V := entry77AffineCurve W C t₀ t
      2 * t * (t - 1) ≠ 0 ∧
      ‖V.a₁ - W.a₁‖ < 1 ∧ ‖V.a₂ - W.a₂‖ < 1 ∧
      ‖V.a₃ - W.a₃‖ < 1 ∧ ‖V.a₄ - W.a₄‖ < 1 ∧
      ‖V.a₆ - W.a₆‖ < 1 ∧ ‖V.Δ - W.Δ‖ < 1 ∧
      ‖V.a₁‖ ≤ 1 ∧ ‖V.a₂‖ ≤ 1 ∧ ‖V.a₃‖ ≤ 1 ∧
      ‖V.a₄‖ ≤ 1 ∧ ‖V.a₆‖ ≤ 1 ∧ ‖V.Δ‖ = 1 := by
  obtain ⟨δ, hδ, hδR, hdisc⟩ :=
    entry77Disc26 W C t₀ R hR h₁ h₂ h₃ h₄ h₆ hΔ
  have htwo : (2 : K) ≠ 0 := by
    intro h
    exact hD (by rw [h, zero_mul, zero_mul])
  have hzero : t₀ ≠ 0 := by
    intro h
    apply hD
    rw [h, mul_zero, zero_mul]
  have hone : t₀ - 1 ≠ 0 := by
    intro h
    exact hD (by rw [h, mul_zero])
  refine ⟨min δ (min ‖t₀‖ ‖t₀ - 1‖),
    lt_min hδ (lt_min (norm_pos_iff.mpr hzero) (norm_pos_iff.mpr hone)),
    le_trans (min_le_left _ _) hδR, ?_⟩
  intro t ht
  have htδ : ‖t - t₀‖ < δ := (lt_min_iff.mp ht).1
  have htzero : t ≠ 0 := by
    intro h
    have hlt : ‖t - t₀‖ < ‖t₀‖ :=
      (lt_min_iff.mp (lt_min_iff.mp ht).2).1
    rw [h, zero_sub, norm_neg] at hlt
    exact (lt_irrefl _) hlt
  have htone : t - 1 ≠ 0 := by
    intro h
    have hlt : ‖t - t₀‖ < ‖t₀ - 1‖ :=
      (lt_min_iff.mp (lt_min_iff.mp ht).2).2
    rw [sub_eq_zero.mp h, norm_sub_rev (1 : K) t₀] at hlt
    exact (lt_irrefl _) hlt
  exact ⟨mul_ne_zero (mul_ne_zero htwo htzero) htone, hdisc t htδ⟩

end

end Q484.Katz

#print axioms Q484.Katz.entry77Disc26
#print axioms Q484.Katz.entry77Disc26_nonzero
