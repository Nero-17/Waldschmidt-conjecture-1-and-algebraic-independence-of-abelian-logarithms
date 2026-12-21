import Q484.HeightFull.GridSigmaValues
namespace Q484.Height.MarkedProjection
noncomputable section
variable {C G : Type*} [AddCommGroup C] [AddCommGroup G]

theorem gridUniformFactor (u : ℂ →+ C) (uniformMap : ℂ →+ G)
    (surj : Function.Surjective u) (ker : ∀ z, u z = 0 → uniformMap z = 0) :
    ∃ f : C →+ G, ∀ z, f (u z) = uniformMap z := by
  choose r hr using surj
  have same {a b : ℂ} (h : u a = u b) : uniformMap a = uniformMap b := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact ker _ (by rw [map_sub,h,sub_self])
  refine ⟨{ toFun := fun x => uniformMap (r x)
            map_zero' := (same ((hr 0).trans (map_zero u).symm)).trans (map_zero uniformMap)
            map_add' := fun a b => (same (show u (r (a+b)) = u (r a+r b) by
              rw [map_add,hr,hr,hr])).trans (map_add uniformMap _ _) },fun z => same (hr _)⟩
#print axioms gridUniformFactor
end
end Q484.Height.MarkedProjection
