import Q484.HeightFull.VectorComplex
namespace Q484.HeightFull
open Filter Topology
variable {G : Type*} [AddCommGroup G] (s r : ℂ → G) (i : ℂ →+ G) (p : ℂ → ℂ)

theorem vectorChordTranslate (w : ℂ)
    (transition : ∀ᶠ z in 𝓝[≠] (0 : ℂ), s z = r z + i (1 / p z)) :
    ∀ᶠ z in 𝓝[≠] (-w), s (z+w) = r (z+w) + i (1 / p (z+w)) := by
  have ha : AnalyticAt ℂ (fun z : ℂ => z+w) (-w) := analyticAt_id.add analyticAt_const
  have ht : Tendsto (fun z : ℂ => z+w) (𝓝[≠] (-w)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [neg_add_cancel] using ha.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(-w)}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact fun h => hz (eq_neg_of_add_eq_zero_left h)
  exact ht.eventually transition

theorem vectorChordOddAverage (v : ℂ → ℂ) (inj : Function.Injective i)
    (sum : ∀ z, i (v z) = s z + s (-z)) (z : ℂ) :
    s (-z) - i (v (-z) / 2) = -(s z - i (v z / 2)) := by
  have he : v (-z) = v z := inj (by rw [sum,sum,neg_neg,add_comm])
  have h : i (v z / 2) + i (v z / 2) = s z + s (-z) := by
    rw [← map_add,add_halves,sum]
  rw [he]
  calc
    _ = -(s z - i (v z / 2)) + ((s z + s (-z)) - (i (v z / 2) + i (v z / 2))) := by abel
    _ = _ := by rw [h,sub_self,add_zero]

theorem vectorChordOddTransition (v u : ℂ → ℂ) (inj : Function.Injective i)
    (sv : ∀ z, i (v z) = s z + s (-z)) (ru : ∀ z, i (u z) = r z + r (-z))
    (odd : ∀ᶠ z in 𝓝[≠] (0 : ℂ), p (-z) = -p z)
    (transition : ∀ᶠ z in 𝓝[≠] (0 : ℂ), s z = r z + i (1 / p z)) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), s z - i (v z / 2) = r z - i (u z / 2) + i (1 / p z) := by
  have ht : Tendsto (fun z : ℂ => -z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : ContinuousAt (fun z : ℂ => -z) 0 := by fun_prop
      simpa only [neg_zero] using h.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact neg_ne_zero.mpr hz
  filter_upwards [odd,transition,ht.eventually transition] with z hp hs hn
  change s (-z) = r (-z) + i (1 / p (-z)) at hn
  have he : v z = u z := by
    apply inj
    rw [sv,ru,hs,hn,hp,div_neg_eq_neg_div,map_neg]
    abel
  rw [he,hs]
  abel

#print axioms vectorChordTranslate
#print axioms vectorChordOddAverage
#print axioms vectorChordOddTransition
end Q484.HeightFull
