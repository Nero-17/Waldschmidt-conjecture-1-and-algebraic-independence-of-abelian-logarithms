import JActualSixth20
namespace Q484.Height
variable {p : ℕ} [Fact p.Prime] {M Y V I : Type}
    [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup Y] [Module ℤ_[p] Y]
    [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
    [IsScalarTower ℤ_[p] ℚ_[p] V] [DecidableEq I]

theorem fine20AxesOpenChart (j : M →ₗ[ℤ_[p]] V) (φ : M →ₗ[ℤ_[p]] Y)
    (log : Y →ₗ[ℤ_[p]] ℚ_[p]) (f : V →ₗ[ℚ_[p]] ℚ_[p])
    (comm : ∀ x, f (j x) = log (φ x))
    (clear : ∀ v, ∃ (a : ℤ_[p]) (x : M), a ≠ 0 ∧ j x = a • v)
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] [CompactSpace Y]
    (U : Submodule ℤ_[p] Y) (hu : IsOpen (U : Set Y))
    (w : ℚ_[p] → ℚ_[p]) (hw : w 0 = 0)
    (chart : ∀ y ∈ U, y ≠ 0 → ∃ t : ℚ_[p], w (log y) * t = -1)
    (π : LinearMap.ker φ →ₗ[ℤ_[p]] (I → ℤ_[p]))
    (proj : V →ₗ[ℚ_[p]] (I → ℚ_[p]))
    (compat : ∀ x : LinearMap.ker φ, ∀ i,
      algebraMap ℤ_[p] ℚ_[p] (π x i) = proj (j x.val) i)
    (b : Module.Basis (Option I) ℚ_[p] V) (last : f (b none) ≠ 0)
    (drop : proj (b none) = 0)
    (axes : ∀ i, proj (b (some i)) = Pi.single i 1) :
    ∀ i, ∃ x : LinearMap.ker φ, π x i ≠ 0 ∧ ∀ k, k ≠ i → π x k = 0 := by
  letI : Finite (Y ⧸ U) := U.toAddSubgroup.quotient_finite_of_isOpen hu
  refine fine20AxesFiniteQuotient j φ log f comm clear U ?_ π proj compat b last drop axes
  intro y hy z hz he
  by_contra hne
  obtain ⟨t,ht⟩ := chart (y-z) (U.sub_mem hy hz) (sub_ne_zero.mpr hne)
  rw [map_sub, he, sub_self, hw, zero_mul] at ht
  exact (neg_ne_zero.mpr one_ne_zero) ht.symm
end Q484.Height
