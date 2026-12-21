import Mathlib

namespace Q484.N5Rect

open Module

variable {K V W T ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup W] [Module K W]
  [AddCommGroup T] [Module K T]

/-- Split the two families only after evaluating the shared tensor.
The discarded subspace is computed from both families on the same box. -/
theorem sharedTensorQuotient (box : Submodule K V) (tensor : T)
    (station : Bool → ι → T →ₗ[K] (V →ₗ[K] W)) :
    ∃ S : Submodule K V, S ≤ box ∧
      (∀ x, x ∈ S ↔ x ∈ box ∧ ∀ b i, station b i tensor x = 0) ∧
      ∃ g : Bool → ι → (V ⧸ S) →ₗ[K] W,
        (∀ b i, (g b i).comp S.mkQ = station b i tensor) ∧
        ∀ b i, finrank K (LinearMap.range (station b i tensor)) +
          finrank K S ≤ finrank K V := by
  let S := box ⊓ ⨅ b, ⨅ i, LinearMap.ker (station b i tensor)
  have hm (x : V) : x ∈ S ↔ x ∈ box ∧ ∀ b i, station b i tensor x = 0 := by
    simp only [S, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  have hk (b : Bool) (i : ι) : S ≤ LinearMap.ker (station b i tensor) := by
    intro x hx
    exact LinearMap.mem_ker.mpr (((hm x).mp hx).2 b i)
  refine ⟨S, inf_le_left, hm, fun b i => S.liftQ (station b i tensor) (hk b i), ?_, ?_⟩
  · intro b i
    apply LinearMap.ext
    intro x
    rfl
  · intro b i
    exact (add_le_add le_rfl (Submodule.finrank_mono (hk b i))).trans
      (station b i tensor).finrank_range_add_finrank_ker.le

end Q484.N5Rect
