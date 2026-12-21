import Mathlib

open Topology

namespace Q484.Curve

variable {V Z : Type*} [AddCommGroup V] [AddCommGroup Z] [TopologicalSpace V]

theorem period_kernel_inter_local (q : V →+ Z) {U : Set V}
    (h0 : (0 : V) ∈ U) (hi : Set.InjOn q U) :
    U ∩ (q.ker : Set V) = {0} := by
  ext x
  constructor
  · rintro ⟨hx, hq⟩
    change q x = 0 at hq
    exact hi hx h0 (hq.trans (map_zero q).symm)
  · rintro (rfl : x = 0)
    exact ⟨h0, q.ker.zero_mem⟩

theorem period_kernel_zero_open (q : V →+ Z)
    (hloc : ∃ U ∈ 𝓝 (0 : V), Set.InjOn q U) :
    IsOpen ({0} : Set q.ker) := by
  obtain ⟨U, hU, hi⟩ := hloc
  obtain ⟨W, hWU, ho, h0⟩ := mem_nhds_iff.mp hU
  have he : (fun x : q.ker => (x : V)) ⁻¹' W = ({0} : Set q.ker) := by
    ext x
    constructor
    · intro hx
      apply Subtype.ext
      exact hi (hWU hx) (hWU h0) (x.property.trans (map_zero q).symm)
    · rintro (rfl : x = 0)
      exact h0
  rw [← he]
  exact ho.preimage continuous_subtype_val

end Q484.Curve
