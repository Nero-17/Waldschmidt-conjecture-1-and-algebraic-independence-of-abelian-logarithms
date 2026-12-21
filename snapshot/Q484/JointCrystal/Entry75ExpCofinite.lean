import Q484.Crystal.TracePeriodPair

namespace Q484.JointCrystal
open Filter
open scoped Topology

theorem entry75ExpCofinite {C : Type*} [AddCommGroup C]
    (pp : PeriodPair) (exp : ℂ →+ C)
    (ker : ∀ z, exp z = 0 ↔ z ∈ pp.lattice) (z : ℂ) :
    Tendsto exp (𝓝[≠] z) cofinite := by
  have avoid (c : C) : ∀ᶠ w in 𝓝[≠] z, exp w ≠ c := by
    by_cases hc : c ∈ Set.range exp
    · obtain ⟨a,rfl⟩ := hc
      have t : Tendsto (fun w => w - a) (𝓝[≠] z) (𝓝 (z - a)) :=
        (continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
      filter_upwards [eventually_mem_nhdsWithin,
        t.eventually (pp.compl_lattice_sdiff_singleton_mem_nhds (z-a))] with w hw h
      intro e
      apply h
      exact ⟨(ker (w-a)).mp (by rw [map_sub,e,sub_self]),
        fun he => hw (sub_left_injective (show w - a = z - a from he))⟩
    · exact Eventually.of_forall fun w e => hc ⟨w,e⟩
  intro s hs
  have fin : (sᶜ : Set C).Finite := hs
  change ∀ᶠ w in 𝓝[≠] z, exp w ∈ s
  filter_upwards [fin.eventually_all.mpr fun c _ => avoid c] with w h
  exact by_contra fun hn => h (exp w) hn rfl

#print axioms entry75ExpCofinite
end Q484.JointCrystal
