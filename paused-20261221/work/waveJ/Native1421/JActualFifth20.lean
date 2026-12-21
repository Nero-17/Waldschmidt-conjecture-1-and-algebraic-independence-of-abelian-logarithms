import JActualFourth20
namespace Q484.Height
variable {p : ℕ} [Fact p.Prime] {M Y V I : Type}
    [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup Y] [Module ℤ_[p] Y]
    [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
    [IsScalarTower ℤ_[p] ℚ_[p] V] [DecidableEq I]

theorem fine20AxisWitness (j : M →ₗ[ℤ_[p]] V) (φ : M →ₗ[ℤ_[p]] Y)
    (log : Y →ₗ[ℤ_[p]] ℚ_[p]) (f : V →ₗ[ℚ_[p]] ℚ_[p])
    (comm : ∀ x, f (j x) = log (φ x))
    (clear : ∀ v, ∃ (a : ℤ_[p]) (x : M), a ≠ 0 ∧ j x = a • v)
    (kill : ∀ y, log y = 0 → ∃ b : ℤ_[p], b ≠ 0 ∧ b • y = 0)
    (π : LinearMap.ker φ →ₗ[ℤ_[p]] (I → ℤ_[p]))
    (proj : V →ₗ[ℚ_[p]] (I → ℚ_[p]))
    (compat : ∀ x : LinearMap.ker φ, ∀ i,
      algebraMap ℤ_[p] ℚ_[p] (π x i) = proj (j x.val) i)
    (b : Module.Basis (Option I) ℚ_[p] V) (last : f (b none) ≠ 0)
    (drop : proj (b none) = 0)
    (axes : ∀ i, proj (b (some i)) = Pi.single i 1) :
    ∀ i, ∃ x : LinearMap.ker φ, π x i ≠ 0 ∧ ∀ k, k ≠ i → π x k = 0 := by
  intro i
  let v := b (some i) - (f (b (some i)) / f (b none)) • b none
  have hv : f v = 0 := by
    dsimp [v]
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ last, sub_self]
  have hproj : proj v = Pi.single i 1 := by
    dsimp [v]
    rw [map_sub, map_smul, drop, smul_zero, sub_zero, axes]
  obtain ⟨a,x,ha,hx⟩ := clear v
  have hl : log (φ x) = 0 := by
    rw [← comm, hx, ← IsScalarTower.algebraMap_smul ℚ_[p] a v, map_smul, hv, smul_zero]
  obtain ⟨c,hc,hcφ⟩ := kill (φ x) hl
  let z : LinearMap.ker φ := ⟨c • x, by rw [LinearMap.mem_ker, map_smul, hcφ]⟩
  have hz : j z.val = (c*a) • v := by
    change j (c • x) = _
    rw [map_smul, hx, mul_smul]
  have coords (k : I) : algebraMap ℤ_[p] ℚ_[p] (π z k) =
      algebraMap ℤ_[p] ℚ_[p] (c*a) * (Pi.single i (1 : ℚ_[p]) : I → ℚ_[p]) k := by
    rw [compat, hz, ← IsScalarTower.algebraMap_smul ℚ_[p] (c*a) v,
      map_smul, hproj, Pi.smul_apply, smul_eq_mul]
  have hinj := IsFractionRing.injective ℤ_[p] ℚ_[p]
  refine ⟨z, ?_, ?_⟩
  · intro he
    have h := coords i
    rw [he, map_zero, Pi.single_eq_same, mul_one] at h
    exact (map_ne_zero_iff _ hinj).mpr (mul_ne_zero hc ha) h.symm
  · intro k hk
    apply hinj
    rw [coords, Pi.single_eq_of_ne hk, mul_zero, map_zero]
end Q484.Height
