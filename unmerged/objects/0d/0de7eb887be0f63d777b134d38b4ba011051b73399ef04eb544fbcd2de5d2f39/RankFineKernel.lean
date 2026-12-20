import Mathlib

namespace Q484.Height
variable {p : ℕ} [Fact p.Prime] {M V Y : Type*}
    [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup Y] [Module ℤ_[p] Y]
    [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]

theorem rankFineKernel (j : M →ₗ[ℤ_[p]] V) (φ : M →ₗ[ℤ_[p]] Y)
    (log : Y →ₗ[ℤ_[p]] ℚ_[p]) (f : V →ₗ[ℚ_[p]] ℚ_[p])
    (comm : ∀ x, f (j x) = log (φ x))
    (inject : ∀ x, φ x = 0 → j x = 0 → x = 0)
    (clear : ∀ v, ∃ (a : ℤ_[p]) (x : M), a ≠ 0 ∧ j x = a • v)
    (kill : ∀ y, log y = 0 → ∃ b : ℤ_[p], b ≠ 0 ∧ b • y = 0) :
    Submodule.span ℚ_[p] (Set.range fun z : LinearMap.ker φ => j z.val) = LinearMap.ker f ∧
    ∀ (B : LinearMap.BilinForm ℚ_[p] V), (B.restrict (LinearMap.ker f)).Nondegenerate →
      ∀ x : LinearMap.ker φ, (∀ y : LinearMap.ker φ, B (j x.val) (j y.val) = 0) → x = 0 := by
  have mem (x : LinearMap.ker φ) : j x.val ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, comm, LinearMap.mem_ker.mp x.property, map_zero]
  have lift (v : V) (hv : v ∈ LinearMap.ker f) :
      ∃ (c : ℚ_[p]) (x : LinearMap.ker φ), c ≠ 0 ∧ j x.val = c • v := by
    obtain ⟨a, x, ha, hx⟩ := clear v
    have hl : log (φ x) = 0 := by
      rw [← comm, hx, ← IsScalarTower.algebraMap_smul ℚ_[p] a v, map_smul,
        LinearMap.mem_ker.mp hv, smul_zero]
    obtain ⟨b, hb, he⟩ := kill (φ x) hl
    refine ⟨algebraMap ℤ_[p] ℚ_[p] (b*a), ⟨b • x, ?_⟩, ?_, ?_⟩
    · rw [LinearMap.mem_ker, map_smul, he]
    · exact (map_ne_zero_iff _ (IsFractionRing.injective ℤ_[p] ℚ_[p])).mpr (mul_ne_zero hb ha)
    · change j (b • x) = _
      rw [map_smul, hx, smul_smul, IsScalarTower.algebraMap_smul]
  constructor
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x,rfl⟩
      exact mem x
    · intro v hv
      obtain ⟨c,x,hc,he⟩ := lift v hv
      have h : j x.val ∈ Submodule.span ℚ_[p] (Set.range fun z : LinearMap.ker φ => j z.val) :=
        Submodule.subset_span ⟨x,rfl⟩
      rw [he] at h
      simpa only [inv_smul_smul₀ hc] using Submodule.smul_mem _ c⁻¹ h
  · intro B hB x hx
    apply Subtype.ext
    apply inject x.val x.property
    have h : (⟨j x.val, mem x⟩ : LinearMap.ker f) = 0 := by
      apply hB.1
      intro v
      obtain ⟨c,y,hc,he⟩ := lift v.val v.property
      have hz := hx y
      rw [he, map_smul, smul_eq_mul] at hz
      exact (mul_eq_zero.mp hz).resolve_left hc
    exact congrArg Subtype.val h

#print axioms rankFineKernel
end Q484.Height
