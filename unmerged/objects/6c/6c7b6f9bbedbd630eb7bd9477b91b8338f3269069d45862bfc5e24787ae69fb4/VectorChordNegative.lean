import Q484.HeightFull.VectorComplex

namespace Q484.HeightFull
open Filter Topology

theorem vectorChordNegative {G : Type*} [AddCommGroup G]
    (s r : ℂ → G) (i : ℂ →+ G) (T : G → ℂ) (p ζ : ℂ → ℂ) (w : ℂ)
    (chart : ∀ᶠ z in 𝓝[≠] (-w), s (z+w) = r (z+w) + i (1 / p (z+w)))
    (translate : ∀ᶠ z in 𝓝[≠] (-w), ∀ a : ℂ,
      T (s z + s w - r (z+w) + i a) = T (s z + s w - r (z+w)) + a)
    (pole : ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = ζ z - 1 / p z)
    (regular : AnalyticAt ℂ ζ (-w))
    (chord : AnalyticAt ℂ (fun z => T (s z + s w - r (z+w))) (-w)) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f (-w) ∧ ∀ᶠ z in 𝓝[≠] (-w),
      f z = T (s z + s w - s (z+w)) + ζ (z+w) - ζ z - ζ w := by
  obtain ⟨f,hf,he⟩ := pole
  have ha : AnalyticAt ℂ (fun z : ℂ => z+w) (-w) := analyticAt_id.add analyticAt_const
  have ht : Tendsto (fun z : ℂ => z+w) (𝓝[≠] (-w)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [neg_add_cancel] using ha.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(-w)}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact fun h => hz (eq_neg_of_add_eq_zero_left h)
  have hc : AnalyticAt ℂ (fun z : ℂ => f (z+w)) (-w) :=
    by
      let g : ℂ → ℂ := fun z => z+w
      have hfg : AnalyticAt ℂ f (g (-w)) := by simpa [g] using hf
      exact hfg.comp ha
  refine ⟨fun z => T (s z + s w - r (z+w)) + f (z+w) - ζ z - ζ w,
    ((chord.add hc).sub regular).sub analyticAt_const, ?_⟩
  filter_upwards [chart,translate,ht.eventually he] with z hz tr eq
  change f (z+w) = _ at eq
  have h := tr (-(1 / p (z+w)))
  rw [map_neg, ← sub_eq_add_neg] at h
  rw [hz, sub_add_eq_sub_sub, h, eq]
  ring

#print axioms vectorChordNegative
end Q484.HeightFull
