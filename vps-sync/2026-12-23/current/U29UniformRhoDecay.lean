import Q484.Scales.UpperEnvelope
import Q484.Scales.UpperTolerance

namespace Q484.Unnumbered20
open Filter Q484.Scales
open scoped Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

noncomputable def u29UpperRho (m q : ℕ) (ε : ℝ) : ℝ :=
  Real.log (1 + 3*ε) / Real.log 2 + (m : ℝ) / ((m : ℝ) + (q : ℝ))

theorem u29UniformRhoDecay {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ j in atTop,
      let U := (auxU k (m j) : ℝ)
      let q := upperQ a (m j) (D j)
      0 < q ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ (2 : ℝ)^(-(U^350)) →
        let ρ := u29UpperRho (m j) q ε
        0 ≤ ρ ∧ ρ ≤ 2/3 ∧ 0 ≤ ρ * U^101 ∧ ρ * U^101 ≤ U⁻¹ := by
  filter_upwards [h.upper_envelope hk ha 0, h.m_top.eventually (eventually_gt_atTop 0)]
    with j env hm
  intro U q
  let H := (D j : ℝ)^(a/2)
  let tol := (2 : ℝ)^(-(U^350))
  obtain ⟨h8,h12,h4,_⟩ := env
  have hu : 8 ≤ U := h8
  have up : 0 < U := by linarith only [hu]
  have hp : 0 < H := lt_of_lt_of_le (by norm_num : (0:ℝ) < 12) h12
  have mp : (0:ℝ) < m j := Nat.cast_pos.mpr hm
  have hq : (m j : ℝ) * H ≤ (q : ℝ) := Nat.le_ceil _
  have qp : (0:ℝ) < q := (mul_pos mp hp).trans_le hq
  refine ⟨Nat.cast_pos.mp qp,?_⟩
  have hnat : 8 ≤ auxU k (m j) := by unfold U at hu; exact_mod_cast hu
  have budget : ((3 / Real.log 2)*tol + H⁻¹) * U^102 ≤ 1 :=
    (upper_tolerance (D := H) (z := U^102) hnat h4 le_rfl).2.2
  have ratio : (m j : ℝ) / ((m j : ℝ) + (q : ℝ)) ≤ H⁻¹ := by
    rw [← one_div H]
    exact (div_le_div_iff₀ (add_pos mp qp) hp).mpr (by linarith only [hq,mp])
  intro ε he hε ρ
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl₀ : 0 ≤ Real.log (1+3*ε) := Real.log_nonneg (by linarith only [he])
  have hρ : 0 ≤ ρ := add_nonneg (div_nonneg hl₀ hl.le) (div_nonneg mp.le (add_pos mp qp).le)
  have hlog : Real.log (1+3*ε) / Real.log 2 ≤ (3 / Real.log 2)*tol := by
    have hle := Real.log_le_sub_one_of_pos (show 0 < 1+3*ε by positivity)
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hl.le
    change ε ≤ tol at hε
    linarith only [hle,hε]
  have bound : ρ * U^102 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (add_le_add hlog ratio) (pow_nonneg up.le 102)).trans budget
  have inv : ρ * U^101 ≤ U⁻¹ := by
    rw [← one_div U, le_div_iff₀ up, mul_assoc, ← pow_succ]
    exact bound
  have lower : ρ ≤ ρ * U^101 :=
    le_mul_of_one_le_right hρ (one_le_pow₀ (by linarith only [hu] : 1 ≤ U))
  have hi : U⁻¹ ≤ 2/3 := by
    rw [← one_div U, div_le_iff₀ up]
    linarith only [hu]
  exact ⟨hρ,lower.trans (inv.trans hi),hρ.trans lower,inv⟩

theorem u29UniformRhoDecay_limit {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (ε : ℕ → ℝ)
    (he : ∀ᶠ j in atTop, 0 ≤ ε j ∧ ε j ≤
      (2 : ℝ)^(-((auxU k (m (φ j)) : ℝ)^350))) :
    let U := fun j => (auxU k (m (φ j)) : ℝ)
    let ρ := fun j => u29UpperRho (m (φ j)) (upperQ a (m (φ j)) (D (φ j))) (ε j)
    Tendsto ρ atTop (𝓝 0) ∧ Tendsto (fun j => ρ j * U j ^ 101) atTop (𝓝 0) := by
  intro U ρ
  have ht : Tendsto U atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((U_top hk).comp (h.m_top.comp hφ))
  have both : ∀ᶠ j in atTop, 0 ≤ ρ j ∧ ρ j ≤ (U j)⁻¹ ∧
      0 ≤ ρ j * U j ^ 101 ∧ ρ j * U j ^ 101 ≤ (U j)⁻¹ := by
    filter_upwards [hφ.eventually (u29UniformRhoDecay h hk ha), he,
      ht.eventually (eventually_ge_atTop 1)] with j hj ej uj
    obtain ⟨h0,_,hn,hi⟩ := hj.2 (ε j) ej.1 ej.2
    have low : ρ j ≤ ρ j * U j ^ 101 :=
      le_mul_of_one_le_right h0 (one_le_pow₀ uj)
    exact ⟨h0,low.trans hi,hn,hi⟩
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht.inv_tendsto_atTop
    (both.mono fun _ hj => hj.1) (both.mono fun _ hj => hj.2.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht.inv_tendsto_atTop
      (both.mono fun _ hj => hj.2.2.1) (both.mono fun _ hj => hj.2.2.2)⟩

#print axioms u29UniformRhoDecay
#print axioms u29UniformRhoDecay_limit
end Q484.Unnumbered20
