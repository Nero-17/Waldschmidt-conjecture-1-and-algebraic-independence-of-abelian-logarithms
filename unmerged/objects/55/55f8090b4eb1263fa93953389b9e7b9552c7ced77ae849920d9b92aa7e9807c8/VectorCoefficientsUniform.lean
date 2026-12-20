import Q484.HeightFull.VectorCoefficients
import Q484.AddChange.IntegerCost

namespace Q484.Height
open NumberField Q484.Local MvPolynomial Q484.AddChange Module

theorem integerLog_le {F : Type} [Field F] [NumberField F] (M : ℕ) (hM : 0 < M)
    (v : FinitePlace F) : Real.log ((v (M:F))⁻¹) ≤ (finrank ℚ F : ℝ) * Real.log M := by
  classical
  have h := integerCost_le M hM {v}
  rw [Finset.sum_singleton, div_le_iff₀ (by positivity), mul_comm] at h
  exact h

theorem vectorCoefficientsUniform {K : Type} [Field K] [NumberField K] (a : Fin 5 → K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      ∃ (f : FinitePlace F → ℝ) (g : InfinitePlace F → ℝ),
        (∀ v, 0 ≤ f v) ∧ (∀ v, 0 ≤ g v) ∧ (∀ s, coefficientCost s f g ≤ B) ∧
        (∀ (v : FinitePlace F) i, v (algebraMap K F (a i)) ≤ Real.exp (f v)) ∧
        (∀ (v : InfinitePlace F) i, v (algebraMap K F (a i)) ≤ Real.exp (g v)) ∧
        (∀ v, f v ≤ (finrank ℚ F : ℝ) * B) ∧ (∀ v, g v ≤ B) := by
  classical
  let W : Fin 5 → Unit → MvPolynomial Unit K := fun i _ => C (a i)
  obtain ⟨_,c,H,hc,hH,h⟩ := fixedW_envelope W
  have hlog : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg (by exact_mod_cast hc)
  refine ⟨Real.log c + H,add_nonneg hlog hH,?_⟩
  intro F _ _ _
  obtain ⟨_,_,arch,clear⟩ := h F
  refine ⟨fun v => Real.log ((v (c:F))⁻¹),fun _ => H,integerLog_nonneg _,fun _ => hH,?_,?_,?_,?_,
    fun _ => le_add_of_nonneg_left hlog⟩
  · intro s
    unfold coefficientCost
    rw [← Finset.sum_mul, infinite_weight_normalized, one_mul]
    exact add_le_add (integerCost_le c hc s) le_rfl
  · intro v i
    have hclear := clear i () 0
    simp only [W, coeff_map, coeff_C, if_true] at hclear
    obtain ⟨b,hb⟩ := hclear c (Ideal.subset_span (Set.mem_singleton _))
    rw [map_natCast] at hb
    have vp : 0 < v (c:F) := lt_of_le_of_ne (NonnegHomClass.apply_nonneg v _)
      (Ne.symm ((map_ne_zero v).mpr (Nat.cast_ne_zero.mpr hc.ne')))
    rw [Real.exp_log (inv_pos.mpr vp), ← one_div, le_div_iff₀ vp, mul_comm,
      ← map_mul, hb, ← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one F v.maximalIdeal b
  · intro v i
    rw [← InfinitePlace.norm_embedding_eq]
    simpa [W] using arch v.embedding i () 0
  · intro v
    exact (integerLog_le c hc v).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hH) (Nat.cast_nonneg _))

#print axioms integerLog_le
#print axioms vectorCoefficientsUniform
end Q484.Height

