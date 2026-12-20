import Q484.Curve.FiniteRank

namespace Q484.Curve
open Module

/-- The inverse isogeny acts on the projected graph, where its composite
with the first projection is multiplication by the degree. -/
theorem rankEvaluationOfInverse
    {B W : Type*} [AddCommGroup B] [Module ℚ B] [AddCommGroup W] [Module ℚ W]
    (P : B) (S : Set W) (D : Submodule ℚ (B →ₗ[ℚ] W)) [FiniteDimensional ℚ D]
    (G : W → Submodule ℚ (B × W))
    (component : ∀ Y ∈ S, ∃ c : ℚ, c ≠ 0 ∧ (c • P, c • Y) ∈ G Y)
    (inverse : ∀ Y ∈ S, ∃ (n : ℕ) (u : B →ₗ[ℚ] G Y), 0 < n ∧
      (∀ z : G Y, u z.val.1 = n • z) ∧
      (LinearMap.snd ℚ B W).comp ((G Y).subtype.comp u) ∈ D) :
    FiniteDimensional ℚ (Submodule.span ℚ S) ∧
      finrank ℚ (Submodule.span ℚ S) ≤ finrank ℚ D := by
  let ev : D →ₗ[ℚ] W :=
    { toFun := fun f => f.val P
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have incl : Submodule.span ℚ S ≤ LinearMap.range ev := by
    apply Submodule.span_le.mpr
    intro Y hY
    obtain ⟨c, hc, hg⟩ := component Y hY
    obtain ⟨n, u, hn, hi, hd⟩ := inverse Y hY
    have h : u P = (c⁻¹ : ℚ) • n • (⟨(c • P, c • Y), hg⟩ : G Y) := by
      rw [← hi]
      change u P = c⁻¹ • u (c • P)
      rw [map_smul, inv_smul_smul₀ hc]
    refine ⟨(n : ℚ)⁻¹ • (⟨_, hd⟩ : D), ?_⟩
    change (n : ℚ)⁻¹ • (u P).val.2 = Y
    rw [h]
    change (n : ℚ)⁻¹ • (c⁻¹ • n • (c • Y)) = Y
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_comm c⁻¹ (n : ℚ),
      inv_smul_smul₀ hc, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne')]
  exact ⟨FiniteDimensional.of_injective _ (Submodule.inclusion_injective incl),
    (Submodule.finrank_mono incl).trans (LinearMap.finrank_range_le ev)⟩

end Q484.Curve
