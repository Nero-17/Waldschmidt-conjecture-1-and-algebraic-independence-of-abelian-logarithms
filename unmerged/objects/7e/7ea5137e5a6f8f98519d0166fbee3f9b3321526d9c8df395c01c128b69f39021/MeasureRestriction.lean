import Q484.QuantFull.UniformFieldMeasure

namespace Q484.Quant
open MvPolynomial Q484.QuantTheta

variable {ι α M : Type} [NormedField M] {z : ι → M} {r d : ℕ} {E : ℝ}

theorem IntegralMeasure.restrict (h : IntegralMeasure z r E) (e : α ↪ ι) :
    IntegralMeasure (z ∘ e) r E := by
  classical
  obtain ⟨A,hA,bound⟩ := h
  refine ⟨A,hA,?_⟩
  intro f hf hd H hH hc
  have hne : rename e f ≠ 0 := by
    intro he
    exact hf (rename_injective (R := ℤ) e e.injective (he.trans (map_zero _).symm))
  have hc' (m : ι →₀ ℕ) : |((rename e f).coeff m : ℝ)| ≤ H := by
    by_cases hm : (rename e f).coeff m = 0
    · rw [hm, Int.cast_zero, abs_zero]
      exact le_trans (by norm_num) hH
    obtain ⟨a,rfl,_⟩ := coeff_rename_ne_zero e f m hm
    rw [coeff_rename_mapDomain e e.injective]
    exact hc a
  have heval : eval z (MvPolynomial.map (algebraMap ℤ M) (rename e f)) =
      eval (z ∘ e) (MvPolynomial.map (algebraMap ℤ M) f) := by
    rw [← eval₂_eq_eval_map, ← eval₂_eq_eval_map, ← aeval_def, ← aeval_def, aeval_rename]
  have hb := bound _ hne ((totalDegree_rename_le _ _).trans hd) H hH hc'
  rw [heval] at hb
  exact hb

theorem IntegralMeasure.restrictUniform [Fintype α] [Nonempty α]
    [CharZero M] [IsUltrametricDist M] [IsAlgClosed M]
    (h : IntegralMeasure z (d*r) E) (e : α ↪ ι) (hE : 0 < E) :
    UniformFieldMeasure (z ∘ e) r d E := by
  classical
  exact uniformFieldMeasure ((h.restrict e).toField hE)

#print axioms IntegralMeasure.restrict
#print axioms IntegralMeasure.restrictUniform
end Q484.Quant

