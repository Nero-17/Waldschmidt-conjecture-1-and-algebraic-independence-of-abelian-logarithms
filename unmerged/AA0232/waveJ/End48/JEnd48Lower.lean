import Mathlib

namespace Q484.End48

/-- Project global lifts to the trace kernel without changing their local images. -/
theorem traceKernel_finrank_lower
    {V W L M : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W]
    [AddCommGroup L] [Module (ZMod 2) L]
    [AddCommGroup M] [Module (ZMod 2) M]
    (trace : V →ₗ[ZMod 2] W) (incl : W →ₗ[ZMod 2] V)
    (localTrace : L →ₗ[ZMod 2] M) (localIncl : M →ₗ[ZMod 2] L)
    (localize : V →ₗ[ZMod 2] L) (baseLocalize : W →ₗ[ZMod 2] M)
    (splitTrace : ∀ x, trace (incl x) = x)
    (traceComm : ∀ x, baseLocalize (trace x) = localTrace (localize x))
    (inclComm : ∀ x, localize (incl x) = localIncl (baseLocalize x))
    (v : Fin 2 → V)
    (zeroTrace : ∀ j, localTrace (localize (v j)) = 0)
    (independent : LinearIndependent (ZMod 2) (localize ∘ v)) :
    2 ≤ Module.finrank (ZMod 2) (LinearMap.ker trace) := by
  let projected : Fin 2 → LinearMap.ker trace := fun j =>
    ⟨v j - incl (trace (v j)), by
      rw [LinearMap.mem_ker, map_sub, splitTrace, sub_self]⟩
  have images :
      (localize.comp (LinearMap.ker trace).subtype) ∘ projected = localize ∘ v := by
    funext j
    change localize (v j - incl (trace (v j))) = localize (v j)
    rw [map_sub, inclComm, traceComm, zeroTrace, map_zero, sub_zero]
  have h : LinearIndependent (ZMod 2) projected := by
    apply LinearIndependent.of_comp (localize.comp (LinearMap.ker trace).subtype)
    rw [images]
    exact independent
  simpa using h.fintype_card_le_finrank

end Q484.End48
