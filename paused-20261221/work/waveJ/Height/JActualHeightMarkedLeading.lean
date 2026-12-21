import JActualHeightMarkedUnit
namespace Q484.Height

theorem actualMarkedLeading {K : Type*} [NormedField K]
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (t q d σ : K) (ht : t ≠ 0)
    (hq : ‖q - t‖ < ‖t‖) (hσ : ‖σ - q‖ < ‖q‖)
    (hd : ∃ u : K, ‖u‖ = 1 ∧ d = t * u) :
    ‖σ‖ = ‖d‖ ∧ ‖q‖ = ‖t‖ ∧ d ≠ 0 ∧ σ ≠ 0 := by
  have leading (a b : K) (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
    apply le_antisymm
    · have he := ultra (a-b) b
      rwa [sub_add_cancel, max_eq_right h.le] at he
    · have he := ultra (b-a) a
      rw [sub_add_cancel, norm_sub_rev b a] at he
      exact (le_max_iff.mp he).resolve_left (not_le.mpr h)
  obtain ⟨u,hu,e⟩ := hd
  have eq := leading q t hq
  have es := (leading σ q hσ).trans eq
  have ed : ‖d‖ = ‖t‖ := by rw [e,norm_mul,hu,mul_one]
  exact ⟨es.trans ed.symm,eq,norm_ne_zero_iff.mp (by rw [ed]; exact norm_ne_zero_iff.mpr ht),
    norm_ne_zero_iff.mp (by rw [es]; exact norm_ne_zero_iff.mpr ht)⟩
end Q484.Height
