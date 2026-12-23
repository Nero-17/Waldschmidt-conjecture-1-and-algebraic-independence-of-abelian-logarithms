import Q484.Unnumbered.ProjectionBasis
import Q484.Unnumbered.ProjectionZ
import Q484.Unnumbered.FiniteBalls

namespace Q484.OneEquation
open Submodule

theorem n15SaturatedKernelLattice {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (Φ : E →L[ℝ] ℝ) (integral : ∀ x ∈ L, ∃ n : ℤ, Φ x = (n : ℝ))
    (nonzero : ∃ x ∈ L, Φ x ≠ 0) :
    let K := L.comap ((LinearMap.ker Φ.toLinearMap).subtype.restrictScalars ℤ)
    (∀ x : LinearMap.ker Φ.toLinearMap, x ∈ K ↔ (x : E) ∈ L) ∧
    ∃ _hd : DiscreteTopology K, IsZLattice ℝ K ∧
      ∃ w : Fin (Module.finrank ℝ (LinearMap.ker Φ.toLinearMap)) →
        LinearMap.ker Φ.toLinearMap, LinearIndependent ℝ w ∧ span ℤ (Set.range w) = K := by
  intro K
  letI hd : DiscreteTopology K := ZLattice.comap_discreteTopology ℝ L
    (e := (LinearMap.ker Φ.toLinearMap).subtype) continuous_subtype_val Subtype.val_injective
  refine ⟨fun _ => Iff.rfl, hd, ?_⟩
  obtain ⟨v,hv,hne⟩ := nonzero
  let project : E →ₗ[ℝ] LinearMap.ker Φ.toLinearMap :=
    LinearMap.codRestrict (LinearMap.ker Φ.toLinearMap)
      (Φ v • LinearMap.id - Φ.toLinearMap.smulRight v) (by
        intro x
        change Φ (Φ v • x - Φ x • v) = 0
        rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self])
  have sub : span ℝ (L : Set E) ≤
      (span ℝ (K : Set (LinearMap.ker Φ.toLinearMap))).comap project := by
    apply span_le.mpr
    intro x hx
    change project x ∈ span ℝ (K : Set (LinearMap.ker Φ.toLinearMap))
    apply subset_span
    change Φ v • x - Φ x • v ∈ L
    obtain ⟨a,ha⟩ := integral v hv
    obtain ⟨b,hb⟩ := integral x hx
    rw [ha,hb,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul]
    exact L.sub_mem (L.smul_mem a hx) (L.smul_mem b hv)
  rw [IsZLattice.span_top] at sub
  letI full : IsZLattice ℝ K := by
    constructor
    apply eq_top_iff.mpr
    intro y _
    have hin : project (y : E) ∈ span ℝ (K : Set (LinearMap.ker Φ.toLinearMap)) :=
      sub (show (y : E) ∈ (⊤ : Submodule ℝ E) from trivial)
    have eq : project (y : E) = Φ v • y := by
      apply Subtype.ext
      change Φ v • (y : E) - Φ (y : E) • v = Φ v • (y : E)
      rw [show Φ (y : E) = 0 from y.property, zero_smul, sub_zero]
    rw [eq] at hin
    simpa only [inv_smul_smul₀ hne] using
      (span ℝ (K : Set (LinearMap.ker Φ.toLinearMap))).smul_mem (Φ v)⁻¹ hin
  obtain ⟨n,w,_,hw,hk,_⟩ := Q484.Projection.reduced_basis K
    (Q484.Unnumbered.lattice_finite_balls K)
  have hn := (Q484.Projection.zbasis K w hw hk).1
  subst n
  exact ⟨full,w,hw,hk⟩

#print axioms n15SaturatedKernelLattice
end Q484.OneEquation
