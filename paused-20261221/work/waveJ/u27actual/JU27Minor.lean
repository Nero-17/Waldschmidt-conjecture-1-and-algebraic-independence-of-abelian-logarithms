import Q484.Unnumbered.AppALatticeJoinN6

namespace Q484.Tensor

open Q484.Stopping Q484.MovingCompare
open scoped Classical

/-- A minor form vanishing on a finite-index basis annihilates the
entire integral lattice. The very same form keeps its coefficient bound. -/
theorem u27_minor_on_lattice {ι : Type} [Fintype ι]
    {W : Submodule ℚ ((Fin 3 × Fin 3) → ℚ)}
    (T : AddSubgroup (lattice W)) [T.FiniteIndex]
    (v : Module.Basis ι ℤ T)
    (f : ((Fin 3 × Fin 3) → ℤ) →ₗ[ℤ] ℤ)
    (hv : ∀ i, f (v i).val.val = 0) (x : lattice W) :
    f x.val = 0 := by
  let g : T →ₗ[ℤ] ℤ :=
    { toFun := fun t => f t.val.val
      map_add' := fun a b => map_add f a.val.val b.val.val
      map_smul' := fun r a => map_smul f r a.val.val }
  have hg : g = 0 := by
    apply v.ext
    intro i
    exact hv i
  have h := LinearMap.congr_fun hg ⟨T.index • x, T.nsmul_index_mem x⟩
  change f (T.index • x.val) = 0 at h
  rw [map_nsmul, nsmul_eq_mul] at h
  have hn : T.index ≠ 0 := AddSubgroup.FiniteIndex.index_ne_zero
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hn)

theorem u27_minor_separates {ι : Type} [Fintype ι]
    {W : Submodule ℚ ((Fin 3 × Fin 3) → ℚ)}
    (T : AddSubgroup (lattice W)) [T.FiniteIndex]
    (v : Module.Basis ι ℤ T)
    (f : ((Fin 3 × Fin 3) → ℤ) →ₗ[ℤ] ℤ)
    (hv : ∀ i, f (v i).val.val = 0)
    (y : (Fin 3 × Fin 3) → ℤ) (hy : f y ≠ 0) :
    y ∉ lattice W := by
  intro h
  exact hy (u27_minor_on_lattice T v f hv ⟨y, h⟩)

end Q484.Tensor
