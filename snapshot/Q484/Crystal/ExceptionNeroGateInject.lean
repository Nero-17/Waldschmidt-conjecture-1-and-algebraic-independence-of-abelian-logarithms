import Mathlib

namespace Q484.Crystal

theorem exceptionNeroGateInject {L X : Type} [Field L]
    (S : Submodule L (X → L)) [FiniteDimensional L S] :
    ∃ (H : Type) (_ : Fintype H) (G : H → X),
      ∀ f ∈ S, (∀ h, f (G h) = 0) → f = 0 := by
  classical
  let point : X → S →ₗ[L] L := fun x => (LinearMap.proj x).comp S.subtype
  obtain ⟨H,G,_,hs,hi⟩ := exists_linearIndependent' L point
  letI : Finite H := hi.finite
  refine ⟨H,Fintype.ofFinite H,G,?_⟩
  intro f hf hz
  let test : (S →ₗ[L] L) →ₗ[L] L :=
    { toFun := fun φ => φ ⟨f,hf⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hker : Submodule.span L (Set.range point) ≤ LinearMap.ker test := by
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨h,rfl⟩
    exact LinearMap.mem_ker.mpr (hz h)
  funext x
  exact LinearMap.mem_ker.mp (hker (Submodule.subset_span ⟨x,rfl⟩))

#print axioms exceptionNeroGateInject
end Q484.Crystal
