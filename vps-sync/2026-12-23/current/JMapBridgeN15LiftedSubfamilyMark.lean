import N15RenameClearMarked
import JMapHeightN15Length
import Q484Recovery137Cond
import Q484Recovery138Cond

namespace Q484.N15
open MvPolynomial Q484.Quant
open scoped Classical

/- Conditional bridge at Q484Recovery135, immediately after the lifted
coordinates from Q484Recovery134 and before the restriction in recovery135Cond.
Instantiate j and hn with the actual selected basis and its dimension,
replace hq and hm by the quotient and marking identities there, obtain hc
from the common disk multiplier and discharge full from the full-length
marked measure at the specified exponent. No measure for a subfamily is input. -/
theorem n15LiftedSubfamilyMark {T L : Type} [Fintype T] [NormedField L]
    [IsUltrametricDist L] {g n c r : ℕ} {D : ℝ}
    (j : Fin g ↪ Fin n) (hn : n = 2*g) (_hr : 2 ≤ r) (hc : 0 < c) (hD : 0 < D)
    (z : Fin n ⊕ T → L) (zq : Fin g ⊕ T → L) (marked : Fin n ⊕ T → L)
    (hq : zq = z ∘ Sum.map j id) (hm : marked = fun i => (c : L) * z i)
    (full : IntegralMeasure marked r D) :
    Fintype.card (Fin n ⊕ T) = Fintype.card (Q484.Measure.N15Index g (Fintype.card T)) ∧
    ∃ A : ℝ, 0 < A ∧ ∀ (α : Type) (e : α ↪ (Fin g ⊕ T)),
      ∀ f : MvPolynomial α ℤ, f ≠ 0 → f.totalDegree ≤ r →
      let p := clearMarked c r (rename (Sum.map j (id : T → T) ∘ e) f)
      rename (Sum.map j (id : T → T)) (rename e (clearMarked c r f)) = p ∧
      rename (Sum.map j (id : T → T)) (clearMarked c r (rename e f)) = p ∧
      p ≠ 0 ∧ p.totalDegree = f.totalDegree ∧
      eval marked (MvPolynomial.map (algebraMap ℤ L) p) =
        (c : L)^r * eval (zq ∘ e) (MvPolynomial.map (algebraMap ℤ L) f) ∧
      ∀ H : ℝ, 2 ≤ H → (∀ m, |(f.coeff m : ℝ)| ≤ H) →
        0 < ‖eval (zq ∘ e) (MvPolynomial.map (algebraMap ℤ L) f)‖ ∧
        -Real.log ‖eval (zq ∘ e) (MvPolynomial.map (algebraMap ℤ L) f)‖ ≤
          (2 : ℝ) ^ (A * Real.log H ^ D) := by
  constructor
  · rw [Fintype.card_sum, Fintype.card_fin, hn,
      (Q484.Measure.n15_length_iff g (Fintype.card T)).1]
  rw [hm] at full
  obtain ⟨A,hA,bound⟩ := recovery138_measure (z := z) hc hD full
  refine ⟨A,hA,?_⟩
  intro α e f hf hd p
  let J : (Fin g ⊕ T) ↪ (Fin n ⊕ T) :=
    Function.Embedding.sumMap j (Function.Embedding.refl T)
  let b := e.trans J
  obtain ⟨eq,_,_,_,_,pres⟩ := n15RenameClearMarked b c r f
  obtain ⟨_,nz,deg,_⟩ := pres hc hf hd
  have twice : rename J (rename e (clearMarked c r f)) = p := by
    rw [rename_rename]
    exact eq
  have reindex : eval z (MvPolynomial.map (algebraMap ℤ L) (rename b f)) =
      eval (zq ∘ e) (MvPolynomial.map (algebraMap ℤ L) f) := by
    rw [hq, ← eval₂_eq_eval_map, ← eval₂_eq_eval_map, ← aeval_def, ← aeval_def, aeval_rename]
    <;> rfl
  refine ⟨twice,?_,nz,deg,?_,?_⟩
  · rw [← (n15RenameClearMarked e c r f).1]
    exact twice
  · have peq : p = n15ClearScale (rename b f) r (c : ℤ) := rfl
    have scaled := n15_clear_scale_eval (algebraMap ℤ L) (rename b f) r (c : ℤ) z
      ((totalDegree_rename_le _ _).trans hd)
    rw [hm, peq, ← reindex]
    simpa only [map_natCast] using scaled
  intro H hH coeffBound
  have nonzero : rename b f ≠ 0 := by
    intro h
    exact hf (rename_injective (R := ℤ) b b.injective (h.trans (map_zero _).symm))
  have coeffs (m : (Fin n ⊕ T) →₀ ℕ) : |((rename b f).coeff m : ℝ)| ≤ H := by
    by_cases h : (rename b f).coeff m = 0
    · rw [h, Int.cast_zero, abs_zero]
      exact le_trans (by norm_num) hH
    obtain ⟨u,rfl,_⟩ := coeff_rename_ne_zero b f m h
    rw [coeff_rename_mapDomain b b.injective]
    exact coeffBound u
  have result := bound _ nonzero ((totalDegree_rename_le _ _).trans hd) H hH coeffs
  rw [reindex] at result
  exact result

#print axioms n15LiftedSubfamilyMark
end Q484.N15
