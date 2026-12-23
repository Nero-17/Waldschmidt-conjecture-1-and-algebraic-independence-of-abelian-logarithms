import Q484.QuantFull.MeasureRestriction
import Q484.QuantFull.AllMeasureBases
namespace Q484.Quant
open MvPolynomial Q484.QuantTheta

theorem recovery135Cond {K M T α : Type} [Field K] [NormedField M] [Algebra K M]
    [CharZero M] [IsUltrametricDist M] [Fintype T] [Nonempty α] {g r : ℕ}
    (z : Fin g ⊕ T → M)
    (hm : measuredCoordinates (K:=K) (2*g + Fintype.card T) z)
    (hr : 2 ≤ r) {E : ℝ} (he : criticalExponent (2*g + Fintype.card T) r < E) :
    (∀ e : α ↪ (Fin g ⊕ T), IntegralMeasure (z ∘ e) r E) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ e : α ↪ (Fin g ⊕ T), ∀ f : MvPolynomial α ℤ,
      f ≠ 0 → f.totalDegree ≤ r → ∀ H : ℝ, 2 ≤ H → (∀ m, |(f.coeff m : ℝ)| ≤ H) →
      0 < ‖eval (z ∘ e) (MvPolynomial.map (algebraMap ℤ M) f)‖ ∧
      -Real.log ‖eval (z ∘ e) (MvPolynomial.map (algebraMap ℤ M) f)‖ ≤
        (2 : ℝ) ^ (c * Real.log H ^ E) := by
  classical
  by_cases hne : Nonempty (Fin g ⊕ T)
  · have hE : 0 ≤ E := le_trans (by unfold criticalExponent; positivity) he.le
    have h := (exactHeightMeasure_iff_integral hE).mp ((hm.2 hne).1 r hr E he)
    refine ⟨fun e => h.restrict e,?_⟩
    obtain ⟨A,hA,bound⟩ := h
    refine ⟨A,hA,?_⟩
    intro e
    intro f hf hd H hH hc
    have hne : rename e f ≠ 0 := by
      intro he
      exact hf (rename_injective (R := ℤ) e e.injective (he.trans (map_zero _).symm))
    have hc' (m : (Fin g ⊕ T) →₀ ℕ) : |((rename e f).coeff m : ℝ)| ≤ H := by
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
  · have impossible (e : α ↪ (Fin g ⊕ T)) : False := hne ⟨e (Classical.arbitrary α)⟩
    exact ⟨fun e => (impossible e).elim,1,one_pos,fun e => (impossible e).elim⟩
end Q484.Quant
