import Mathlib

namespace Q484.End48

open Module

variable {G L U W : Type*}
  [AddCommGroup G] [Module (ZMod 2) G]
  [AddCommGroup L] [Module (ZMod 2) L]
  [AddCommGroup U] [Module (ZMod 2) U]
  [AddCommGroup W] [Module (ZMod 2) W]

theorem firstCoordinate_injective
    (descent : G →ₗ[ZMod 2] U × U)
    (localize : G →ₗ[ZMod 2] L)
    (units : U →ₗ[ZMod 2] W)
    (first second : L →ₗ[ZMod 2] W)
    (hdescent : Function.Injective descent)
    (hunits : Function.Injective units)
    (hfirst : Function.Injective first)
    (comm₁ : ∀ x, first (localize x) = units (descent x).1)
    (comm₂ : ∀ x, second (localize x) = units (descent x).2) :
    Function.Injective ((LinearMap.fst (ZMod 2) U U).comp descent) := by
  intro x y h
  change (descent x).1 = (descent y).1 at h
  have hxy : localize x = localize y := by
    apply hfirst
    rw [comm₁, comm₁, h]
  apply hdescent
  refine Prod.ext h (hunits ?_)
  rw [← comm₂, ← comm₂, hxy]

theorem traceKernel_rank [FiniteDimensional (ZMod 2) U]
    (descent : G →ₗ[ZMod 2] U × U)
    (localize : G →ₗ[ZMod 2] L)
    (units : U →ₗ[ZMod 2] W)
    (first second : L →ₗ[ZMod 2] W)
    (hdescent : Function.Injective descent)
    (hunits : Function.Injective units)
    (hfirst : Function.Injective first)
    (comm₁ : ∀ x, first (localize x) = units (descent x).1)
    (comm₂ : ∀ x, second (localize x) = units (descent x).2)
    (hu : finrank (ZMod 2) U ≤ 2)
    (points : Fin 2 → G)
    (hind : LinearIndependent (ZMod 2) (localize ∘ points)) :
    finrank (ZMod 2) G = 2 := by
  have hi := firstCoordinate_injective descent localize units first second
    hdescent hunits hfirst comm₁ comm₂
  letI := FiniteDimensional.of_injective
    ((LinearMap.fst (ZMod 2) U U).comp descent) hi
  apply le_antisymm
  · exact (LinearMap.finrank_le_finrank_of_injective _ hi).trans hu
  · have h : LinearIndependent (ZMod 2) points :=
      LinearIndependent.of_comp localize hind
    simpa using h.fintype_card_le_finrank

#print axioms traceKernel_rank
end Q484.End48
