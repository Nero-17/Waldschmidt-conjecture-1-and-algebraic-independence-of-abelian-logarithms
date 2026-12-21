import Q484.HeightComplex.MarkedZetaPrincipal

namespace Q484.Crystal.NeroFirstCopy
open Filter Topology

theorem firstVeluTraceLimit {ι : Type*} [Fintype ι] [Zero ι] [DecidableEq ι]
    (Z T : ℂ → ℂ) (h : ι → ℂ) (h0 : h 0 = 0) (a S : ℂ) (ha : a ≠ 0)
    (src : Tendsto (fun z => Z z - 1 / z) (𝓝[≠] 0) (𝓝 0))
    (tgt : Tendsto (fun z => T z - 1 / z) (𝓝[≠] 0) (𝓝 0))
    (reg : ∀ i, i ≠ 0 → ContinuousAt Z (h i)) :
    Tendsto (fun z => T (a*z) - ((∑ i, Z (z + h i)) -
      (∑ i ∈ Finset.univ.erase 0, Z (h i)) + S*z) / a) (𝓝[≠] 0) (𝓝 0) := by
  have hz : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have mul : Tendsto (fun z => a*z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hz.const_mul a, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hne
    exact mul_ne_zero ha (show z ≠ 0 from hne)
  have rest : Tendsto (fun z => ∑ i ∈ Finset.univ.erase 0, Z (z + h i))
      (𝓝[≠] 0) (𝓝 (∑ i ∈ Finset.univ.erase 0, Z (h i))) := by
    refine tendsto_finsetSum _ fun i hi => ?_
    exact (reg i (Finset.mem_erase.mp hi).1).tendsto.comp
      (show Tendsto (fun z => z + h i) (𝓝[≠] 0) (𝓝 (h i)) by
        simpa using hz.add_const (h i))
  have lim := (tgt.comp mul).sub
    (((src.add (rest.sub_const (∑ i ∈ Finset.univ.erase 0, Z (h i)))).add
      (hz.const_mul S)).div_const a)
  simp only [sub_self, mul_zero, add_zero, zero_div] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with z hne
  have nz : z ≠ 0 := hne
  simp only [Function.comp_apply, Pi.sub_apply, Pi.add_apply, Pi.div_apply]
  rw [← Finset.add_sum_erase Finset.univ (fun i => Z (z + h i)) (Finset.mem_univ 0),
    h0, add_zero]
  field_simp
  <;> ring

#print axioms firstVeluTraceLimit
end Q484.Crystal.NeroFirstCopy
