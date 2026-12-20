import Q484.HeightFull.VectorCoefficients
import Q484.AddChange.IntegerCost

namespace Q484.Height
open NumberField Q484.Local MvPolynomial Q484.AddChange Module

theorem integerLog_receive {F L : Type} [Field F] [NumberField F] [NormedField L]
    (q : ℕ) [Fact q.Prime] [NormedAlgebra ℚ_[q] L] (M : ℕ) (hM : 0 < M)
    (v : FinitePlace F) (σ : F →+* L) (t : ℝ) (hnorm : ∀ x, v x ^ t = ‖σ x‖) :
    Real.log ((v (M:F))⁻¹) * t = Real.log (‖(M:ℚ_[q])‖⁻¹) := by
  have vp : 0 < v (M:F) := lt_of_le_of_ne (NonnegHomClass.apply_nonneg v _)
    (Ne.symm ((map_ne_zero v).mpr (Nat.cast_ne_zero.mpr hM.ne')))
  have eq : v (M:F) ^ t = ‖(M:ℚ_[q])‖ := by
    rw [hnorm, map_natCast, ← norm_algebraMap' L (M:ℚ_[q]), map_natCast]
  rw [Real.log_inv, Real.log_inv, ← eq, Real.log_rpow vp, neg_mul, mul_comm]

theorem vectorCoefficientsUniform {K : Type} [Field K] [NumberField K] (a : Fin 5 → K) :
    ∃ (M : ℕ) (C : ℝ), 0 < M ∧ 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      let f := fun v : FinitePlace F => Real.log ((v (M:F))⁻¹)
      let g := fun _ : InfinitePlace F => C
      (∀ v, 0 ≤ f v) ∧ (∀ v, 0 ≤ g v) ∧ (∀ s, coefficientCost s f g ≤ Real.log M + C) ∧
        (∀ (v : FinitePlace F) i, v (algebraMap K F (a i)) ≤ Real.exp (f v)) ∧
        (∀ (v : InfinitePlace F) i, v (algebraMap K F (a i)) ≤ Real.exp (g v)) := by
  classical
  let W : Fin 5 → Unit → MvPolynomial Unit K := fun i _ => C (a i)
  obtain ⟨_,c,H,hc,hH,h⟩ := fixedW_envelope W
  refine ⟨c,H,hc,hH,?_⟩
  intro F _ _ _
  obtain ⟨_,_,arch,clear⟩ := h F
  refine ⟨integerLog_nonneg _,fun _ => hH,?_,?_,?_⟩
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

#print axioms integerLog_receive
#print axioms vectorCoefficientsUniform
end Q484.Height

