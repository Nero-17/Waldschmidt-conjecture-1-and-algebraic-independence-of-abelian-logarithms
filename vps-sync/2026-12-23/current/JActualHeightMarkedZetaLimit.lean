import JActualHeightMarkedDerivative
open Filter Topology
namespace Q484.Height
theorem actualMarkedZetaLimit {K : Type*} [NontriviallyNormedField K]
    (ultra : ∀ a b : K, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (s ζ : K → K) (C D : ℝ)
    (hs : ∀ᶠ z in 𝓝[≠] (0 : K), ‖s z - z‖ ≤ C * ‖z‖ ^ 5)
    (hz : ∀ᶠ z in 𝓝[≠] (0 : K), ‖ζ z - 1 / z‖ ≤ D * ‖z‖ ^ 3) :
    Tendsto (fun z => ζ z - 1 / s z) (𝓝[≠] (0 : K)) (𝓝 0) := by
  have ht : Tendsto (fun z : K => z) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (fun z : K => C * ‖z‖ ^ 4) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (ht.norm.pow 4).const_mul C
  have h3 : Tendsto (fun z : K => (D+C) * ‖z‖ ^ 3) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (ht.norm.pow 3).const_mul (D+C)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun z => norm_nonneg _)
  filter_upwards [self_mem_nhdsWithin,hs,hz,h4.eventually (gt_mem_nhds zero_lt_one)]
    with z hne hsz hzz hsmall
  have hn : z ≠ 0 := hne
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hn
  have hlt : ‖s z - z‖ < ‖z‖ := hsz.trans_lt (by
    calc
      C * ‖z‖ ^ 5 = C * ‖z‖ ^ 4 * ‖z‖ := by ring
      _ < ‖z‖ := mul_lt_of_lt_one_left hp hsmall)
  have he : ‖s z‖ = ‖z‖ := by
    apply le_antisymm
    · have hu := ultra (s z-z) z
      rwa [sub_add_cancel, max_eq_right hlt.le] at hu
    · have hu := ultra (z-s z) (s z)
      rw [sub_add_cancel,norm_sub_rev z (s z)] at hu
      exact (le_max_iff.mp hu).resolve_left (not_le.mpr hlt)
  have hsn : s z ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; exact hp.ne')
  have hi : ‖1 / z - 1 / s z‖ ≤ C * ‖z‖ ^ 3 := by
    rw [show 1 / z - 1 / s z = (s z - z) / (z * s z) by field_simp,
        norm_div,norm_mul,he]
    apply (div_le_iff₀ (mul_pos hp hp)).mpr
    exact hsz.trans_eq (by ring)
  rw [show ζ z - 1 / s z = (ζ z - 1 / z) + (1 / z - 1 / s z) by ring,add_mul]
  exact (norm_add_le _ _).trans (add_le_add hzz hi)
end Q484.Height
