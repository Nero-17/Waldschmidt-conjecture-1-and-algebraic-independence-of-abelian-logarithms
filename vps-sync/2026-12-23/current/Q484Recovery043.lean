import Mathlib.Analysis.Normed.Field.Basic
namespace Q484.Height
private theorem recovery043_tail {K : Type*} [NormedField K]
    (ultra : ∀ a b : K, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    {x y : K} (h : ‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  apply le_antisymm
  · calc
      ‖x‖ = ‖x-y+y‖ := by rw [sub_add_cancel]
      _ ≤ max ‖x-y‖ ‖y‖ := ultra _ _
      _ ≤ ‖y‖ := max_le h.le le_rfl
  · by_contra! hx
    have hy := ultra (y-x) x
    rw [sub_add_cancel, norm_sub_rev] at hy
    exact (max_lt h hx).not_ge hy

theorem recovery043_unit {K : Type*} [NormedField K]
    (ultra : ∀ a b : K, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (q σ d : K → K) (t : K) (ht : t ≠ 0)
    (hq : ‖q t - t‖ < ‖t‖)
    (hs : ‖σ (q t) - q t‖ < ‖q t‖)
    (hd : ∃ u : K, ‖u‖ = 1 ∧ d t = t * u) :
    ‖d t‖ = ‖t‖ ∧ ‖q t‖ = ‖t‖ ∧ ‖σ (q t)‖ = ‖q t‖ ∧
      d t ≠ 0 ∧ q t ≠ 0 ∧ σ (q t) ≠ 0 ∧ ‖σ (q t) / d t‖ = 1 := by
  obtain ⟨u,hu,hdu⟩ := hd
  have ed : ‖d t‖ = ‖t‖ := by rw [hdu,norm_mul,hu,mul_one]
  have eq := recovery043_tail ultra hq
  have es := recovery043_tail ultra hs
  have pos := norm_pos_iff.mpr ht
  refine ⟨ed,eq,es,norm_pos_iff.mp (ed.symm ▸ pos : 0 < ‖d t‖),
    norm_pos_iff.mp (by rw [eq]; exact pos),norm_pos_iff.mp (by rw [es,eq]; exact pos),?_⟩
  rw [norm_div,es,eq,ed,div_self pos.ne']
end Q484.Height
