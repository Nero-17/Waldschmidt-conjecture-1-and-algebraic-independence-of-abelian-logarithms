import Q484.TenBridge.D11CubicRing

namespace Q484.TenBridge
noncomputable section

theorem d11OriginPrincipal23 :
    Ideal.span ({d11Var 0, d11Var 1} : Set D11Ring) =
      Ideal.span ({d11Var 0} : Set D11Ring) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro x hx
    rcases (show x = d11Var 0 ∨ x = d11Var 1 from hx) with rfl | rfl
    · exact Ideal.subset_span (Set.mem_singleton _)
    · apply Ideal.mem_span_singleton.mpr
      refine ⟨d11Var 0 ^ 2 - d11Var 1 ^ 2, ?_⟩
      calc
        d11Var 1 = d11Var 0 ^ 3 - d11Var 0 * d11Var 1 ^ 2 := d11_equation
        _ = _ := by ring
  · exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

#print axioms d11OriginPrincipal23
end
end Q484.TenBridge
