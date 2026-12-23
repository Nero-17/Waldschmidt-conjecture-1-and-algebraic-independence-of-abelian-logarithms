import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Span.Defs

namespace Q484.Projection

/- N6Kodaira, TeX 854. At the power-moment density step for
N6WeakHarmonicJet, instantiate P and the generator v from shifted,
first and sections. Supply the actual single-orbit estimate growth.
The invariant span then has the same radius for sampling interpolation,
with a separate multiplicative bound for each vector. -/
theorem n6OrbitPolynomialGrowth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P : E →ₗ[ℝ] E) (v : E) (R : ℝ) (hR : 0 ≤ R)
    (growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖(P ^ n) v‖ ≤ C * R ^ n) :
    let V := Submodule.span ℝ (Set.range fun n : ℕ => (P ^ n) v)
    (∀ u ∈ V, P u ∈ V) ∧
    ∀ u ∈ V, ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖(P ^ n) u‖ ≤ B * R ^ n := by
  intro V
  obtain ⟨C,hC,hg⟩ := growth
  have both (u : E) (hu : u ∈ V) :
      P u ∈ V ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖(P ^ n) u‖ ≤ B * R ^ n := by
    change u ∈ Submodule.span ℝ (Set.range fun n : ℕ => (P ^ n) v) at hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k,rfl⟩ := hx
      constructor
      · apply Submodule.subset_span
        refine ⟨k + 1, ?_⟩
        change (P ^ (k + 1)) v = P ((P ^ k) v)
        rw [pow_succ']
        <;> rfl
      · refine ⟨C * R ^ k, mul_nonneg hC (pow_nonneg hR k), fun n => ?_⟩
        calc
          ‖(P ^ n) ((P ^ k) v)‖ = ‖(P ^ (n + k)) v‖ := by rw [pow_add] <;> rfl
          _ ≤ C * R ^ (n + k) := hg _
          _ = C * R ^ k * R ^ n := by rw [Nat.add_comm n k, pow_add, mul_assoc]
    | zero =>
      constructor
      · rw [map_zero]
        exact V.zero_mem
      · exact ⟨0, le_rfl, fun n => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨px,A,hA,bx⟩ := hx
      obtain ⟨py,B,hB,by'⟩ := hy
      constructor
      · rw [map_add]
        exact V.add_mem px py
      · refine ⟨A + B, add_nonneg hA hB, fun n => ?_⟩
        rw [map_add, add_mul]
        exact (norm_add_le _ _).trans (add_le_add (bx n) (by' n))
    | smul a x _ hx =>
      obtain ⟨px,A,hA,bx⟩ := hx
      constructor
      · rw [map_smul]
        exact V.smul_mem a px
      · refine ⟨‖a‖ * A, mul_nonneg (norm_nonneg _) hA, fun n => ?_⟩
        rw [map_smul, norm_smul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (bx n) (norm_nonneg a)
  exact ⟨fun u hu => (both u hu).1, fun u hu => (both u hu).2⟩

#print axioms n6OrbitPolynomialGrowth
end Q484.Projection
