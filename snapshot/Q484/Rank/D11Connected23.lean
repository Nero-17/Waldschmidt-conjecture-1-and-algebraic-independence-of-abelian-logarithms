import Q484.Rank.ComponentDescent

namespace Q484.Rank
open Q484.Geometry

theorem d11_component_map23 {G D : Type*} [AddCommGroup G] [AddCommGroup D]
    [TopologicalSpace G] [TopologicalSpace D]
    (H : AddSubgroup G) (T : AddSubgroup D)
    (tr : ∀ a : G, Continuous (fun z : G => a + z))
    (inv : Continuous (fun z : G => -z))
    (trD : ∀ a : D, Continuous (fun z : D => a + z))
    (invD : Continuous (fun z : D => -z))
    (f : G →+ D) (hf : Continuous f) (h : ∀ x ∈ H, f x ∈ T) :
    ∀ y ∈ componentIn H tr inv, f y ∈ componentIn T trD invD := by
  let g : H → T := fun z => ⟨f z, h z z.property⟩
  have hc : Continuous g :=
    (hf.comp continuous_subtype_val).subtype_mk (fun z => h z z.property)
  have h0 : g 0 = 0 := Subtype.ext (map_zero f)
  intro y hy
  obtain ⟨z, hz, rfl⟩ := hy
  refine ⟨g z, ?_, rfl⟩
  change g z ∈ connectedComponent (0 : T)
  simpa only [h0] using hc.mapsTo_connectedComponent 0 hz

#print axioms d11_component_map23
end Q484.Rank
