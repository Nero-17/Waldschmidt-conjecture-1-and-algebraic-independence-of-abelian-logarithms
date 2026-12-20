import Q484.JointCrystal.Entry75GermValue

namespace Q484.JointCrystal
open Filter Topology
open scoped PeriodPair

variable {z t a : ℂ} {f g : ℂ → ℂ}

theorem entry75GermValue.comp_mul (h : entry75GermValue (t*z) f a) (ht : t ≠ 0)
    (eq : ∀ᶠ w in 𝓝[≠] z, g w = f (t*w)) : entry75GermValue z g a := by
  obtain ⟨u,hu,ha,he⟩ := h
  have hm : AnalyticAt ℂ (fun w : ℂ => t*w) z := analyticAt_const.mul analyticAt_id
  have lim : Tendsto (fun w : ℂ => t*w) (𝓝[≠] z) (𝓝[≠] (t*z)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hm.continuousAt.continuousWithinAt,?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with w hw
    exact fun e => hw (mul_left_cancel₀ ht e)
  refine ⟨fun w => u (t*w), hu.comp hm, ha, ?_⟩
  filter_upwards [eq,lim.eventually he] with w hw hv
  exact hw.trans hv

theorem entry75GermPair (L : PeriodPair) (ht : t ≠ 0) (hz : z ∉ L.lattice)
    (htz : t*z ∉ L.lattice)
    (hx : ∀ x ∉ L.lattice, ∀ᶠ w in 𝓝[≠] x, f w = ℘[L] w)
    (pull : ∀ᶠ w in 𝓝[≠] z, g w = f (t*w)) :
    entry75GermValue z f (℘[L] z) ∧ entry75GermValue z g (℘[L] (t*z)) :=
  ⟨entry75GermValue.of_eq (L.analyticOnNhd_weierstrassP z hz) (hx z hz),
   (entry75GermValue.of_eq (L.analyticOnNhd_weierstrassP (t*z) htz) (hx (t*z) htz)).comp_mul ht pull⟩

theorem entry75GermCoords (L : PeriodPair) (ht : t ≠ 0) (hz : z ∉ L.lattice)
    (htz : t*z ∉ L.lattice) (hx : ∀ x ∉ L.lattice, f x = ℘[L] x)
    (pull : ∀ᶠ w in 𝓝[≠] z, g w = f (t*w)) :
    entry75GermValue z f (℘[L] z) ∧ entry75GermValue z g (℘[L] (t*z)) := by
  refine entry75GermPair L ht hz htz ?_ pull
  intro x h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds h)] with w hw
  exact hx w hw

#print axioms entry75GermCoords
end Q484.JointCrystal
