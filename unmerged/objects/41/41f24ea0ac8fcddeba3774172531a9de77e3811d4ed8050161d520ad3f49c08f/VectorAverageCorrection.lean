import Q484.HeightFull.VectorCorrectedGlobal

namespace Q484.HeightFull
open Filter Topology

theorem vectorAverageCorrection {G : Type*} [AddCommGroup G]
    (i : ℂ →+ G) (inj : Function.Injective i)
    (s r a b : ℂ → G) (p g : ℂ → ℂ)
    (ag : AnalyticAt ℂ g 0)
    (tr : ∀ᶠ z in 𝓝[≠] (0 : ℂ), s z - r z = i (g z + 1 / p z))
    (op : ∀ᶠ z in 𝓝[≠] (0 : ℂ), p (-z) = -p z)
    (sa : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ x, a z = s z - i x ∧ i x + i x = s z + s (-z))
    (rb : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ y, b z = r z - i y ∧ i y + i y = r z + r (-z)) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), a z - b z = i (f z + 1/p z) := by
  have hn : AnalyticAt ℂ (fun t : ℂ => -t) 0 := analyticAt_id.neg
  have hm : AnalyticAt ℂ g (-(0:ℂ)) := by simpa using ag
  refine ⟨fun z => (g z - g (-z))/2, (ag.sub (hm.comp (f := fun t : ℂ => -t) hn )).div_const,?_⟩
  have ht : Tendsto (fun z : ℂ => -z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using hn.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact neg_ne_zero.mpr hz
  filter_upwards [tr,ht.eventually tr,op,sa,rb] with z h h' hp ha hb
  obtain ⟨x,hx,ex⟩ := ha
  obtain ⟨y,hy,ey⟩ := hb
  change s (-z) - r (-z) = i (g (-z) + 1 / p (-z)) at h'
  rw [hp,div_neg_eq_neg_div] at h'
  have e : x+x-(y+y) = (g z+1/p z)+(g (-z)+ -(1/p z)) := by
    apply inj
    rw [map_sub,map_add,map_add,map_add,ex,ey,← h,← h']
    abel
  rw [hx,hy,show s z-i x-(r z-i y) = s z-r z-(i x-i y) by abel,h,← map_sub,← map_sub]
  congr 1
  linear_combination -e/2

#print axioms vectorAverageCorrection
end Q484.HeightFull

