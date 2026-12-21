import Mathlib

namespace Q484.Compression

/-- Vanishing on generators extends simultaneously to every test. -/
theorem n5RectSpan_vanish {K V W ι J : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (generators : ι → V) (tests : J → V →ₗ[K] W)
    (zero : ∀ j i, tests j (generators i) = 0)
    {x : V} (hx : x ∈ Submodule.span K (Set.range generators)) :
    ∀ j, tests j x = 0 := by
  intro j
  have h : Submodule.span K (Set.range generators) ≤ LinearMap.ker (tests j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.mpr (zero j i)
  exact LinearMap.mem_ker.mp (h hx)

/-- A single vector in the generated space annihilates every station matrix. -/
theorem n5RectSpan_mulVec {ι J I D : Type*} [Fintype D]
    (generators : ι → D → ℂ) (stations : J → Matrix I D ℂ)
    (zero : ∀ j i, (stations j).mulVec (generators i) = 0)
    {x : D → ℂ} (hx : x ∈ Submodule.span ℂ (Set.range generators)) :
    ∀ j, (stations j).mulVec x = 0 := by
  exact n5RectSpan_vanish generators (fun j => (stations j).mulVecLin) zero hx

end Q484.Compression
