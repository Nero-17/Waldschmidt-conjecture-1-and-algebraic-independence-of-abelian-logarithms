import JActualFifth20
namespace Q484.Height
variable {p : ℕ} [Fact p.Prime] {M Y V I : Type}
    [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup Y] [Module ℤ_[p] Y]
    [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
    [IsScalarTower ℤ_[p] ℚ_[p] V] [DecidableEq I]

theorem fine20AxesFiniteQuotient (j : M →ₗ[ℤ_[p]] V) (φ : M →ₗ[ℤ_[p]] Y)
    (log : Y →ₗ[ℤ_[p]] ℚ_[p]) (f : V →ₗ[ℚ_[p]] ℚ_[p])
    (comm : ∀ x, f (j x) = log (φ x))
    (clear : ∀ v, ∃ (a : ℤ_[p]) (x : M), a ≠ 0 ∧ j x = a • v)
    (U : Submodule ℤ_[p] Y) [Finite (Y ⧸ U)] (hinj : Set.InjOn log (U : Set Y))
    (π : LinearMap.ker φ →ₗ[ℤ_[p]] (I → ℤ_[p]))
    (proj : V →ₗ[ℚ_[p]] (I → ℚ_[p]))
    (compat : ∀ x : LinearMap.ker φ, ∀ i,
      algebraMap ℤ_[p] ℚ_[p] (π x i) = proj (j x.val) i)
    (b : Module.Basis (Option I) ℚ_[p] V) (last : f (b none) ≠ 0)
    (drop : proj (b none) = 0)
    (axes : ∀ i, proj (b (some i)) = Pi.single i 1) :
    ∀ i, ∃ x : LinearMap.ker φ, π x i ≠ 0 ∧ ∀ k, k ≠ i → π x k = 0 := by
  refine fine20AxisWitness j φ log f comm clear ?_ π proj compat b last drop axes
  intro y hy
  letI := Fintype.ofFinite (Y ⧸ U)
  let n := Fintype.card (Y ⧸ U)
  have hn : 0 < n := Fintype.card_pos
  have hq : U.mkQ (n • y) = 0 := by
    rw [map_nsmul]
    exact card_nsmul_eq_zero
  have hu : n • y ∈ U := by
    exact (Submodule.Quotient.mk_eq_zero U).mp hq
  have hz : n • y = 0 := by
    apply hinj hu U.zero_mem
    rw [map_nsmul, hy, smul_zero, map_zero]
  refine ⟨(n : ℤ_[p]), Nat.cast_ne_zero.mpr hn.ne', ?_⟩
  simpa only [Nat.cast_smul_eq_nsmul] using hz
end Q484.Height
