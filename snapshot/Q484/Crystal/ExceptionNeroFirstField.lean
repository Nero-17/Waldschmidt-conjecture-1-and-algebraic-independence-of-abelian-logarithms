import Q484.Crystal.ExceptionNeroWeightTable

namespace Q484.Crystal.NeroFirstCopy

theorem firstField {L H D Y : Type} [Field L] [NumberField L] [Algebra L ℂ]
    [Fintype H] [Fintype Y] (V : H → D → L) (β : H → ℂ)
    (hb : ∀ i, IsAlgebraic ℚ (β i))
    (γ : Y → ℂ) (hg : ∀ i, IsAlgebraic ℚ (γ i)) :
    ∃ E : IntermediateField L ℂ, NumberField E ∧
      ∃ (b : H → E) (y : Y → E) (u : D → E) (imag : E),
        (∀ r, algebraMap E ℂ (b r) = β r) ∧
        (∀ r, algebraMap E ℂ (y r) = γ r) ∧
        (∀ i, u i = ∑ r, algebraMap L E (V r i) * b r) ∧
        (∀ i, algebraMap E ℂ (u i) = exceptionNeroWeighted V β i) ∧
        (∀ a : L, algebraMap E ℂ (algebraMap L E a) = algebraMap L ℂ a) ∧
        imag ^ 2 = -1 ∧ algebraMap E ℂ imag = Complex.I ∧
        (∀ {K : Type} [Field K] (τ : E →+* K) (i : D),
          τ (u i) = ∑ r, (τ.comp (algebraMap L E)) (V r i) * τ (b r)) := by
  classical
  let v : H ⊕ Y → ℂ := Sum.elim β γ
  let S : Finset ℂ := insert Complex.I (Finset.univ.image v)
  let E := IntermediateField.adjoin L (S : Set ℂ)
  have hI : IsIntegral L Complex.I := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (-1 : L), ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0)
    · simp [Complex.I_sq]
  letI : FiniteDimensional L E := by
    apply IntermediateField.finiteDimensional_adjoin
    intro z hz
    have hh : z = Complex.I ∨ ∃ i, v i = z := by simpa [S] using hz
    rcases hh with rfl | ⟨i,rfl⟩
    · exact hI
    · cases i with
      | inl i => exact (hb i).isIntegral.tower_top
      | inr i => exact (hg i).isIntegral.tower_top
  let t : H ⊕ Y → E := fun i => ⟨v i, IntermediateField.subset_adjoin L (S : Set ℂ)
    (show v i ∈ S from Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))⟩
  let imag : E := ⟨Complex.I, IntermediateField.subset_adjoin L (S : Set ℂ) (by simp [S])⟩
  let b : H → E := fun r => t (.inl r)
  let u : D → E := fun i => ∑ r, algebraMap L E (V r i) * b r
  refine ⟨E, NumberField.of_module_finite L E, b, (fun r => t (.inr r)), u, imag,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, fun _ => rfl, ?_, rfl, ?_⟩
  · intro i
    simp only [u, map_sum, map_mul]
    rfl
  · apply (algebraMap E ℂ).injective
    rw [map_pow, map_neg, map_one]
    exact Complex.I_sq
  · intro K _ τ i
    simp only [u, map_sum, map_mul, RingHom.comp_apply]

theorem firstFieldRows {L J I : Type} [Field L] [Algebra L ℂ] {k : ℕ}
    (E : IntermediateField L ℂ) (Φ : J → (Fin k → Fin 2) → L)
    (B : I → Matrix (Fin 2) (Fin 2) L) :
    ∃ (Φ' : J → (Fin k → Fin 2) → E) (B' : I → Matrix (Fin 2) (Fin 2) E),
      (∀ j a, Φ' j a = algebraMap L E (Φ j a)) ∧
      (∀ i, B' i = (B i).map (algebraMap L E)) ∧
      (∀ j a, algebraMap E ℂ (Φ' j a) = algebraMap L ℂ (Φ j a)) ∧
      (∀ i, (B' i).map (algebraMap E ℂ) = (B i).map (algebraMap L ℂ)) ∧
      (∀ j a, Φ' j a ≠ 0 → Φ j a ≠ 0) := by
  refine ⟨(fun j a => algebraMap L E (Φ j a)), (fun i => (B i).map (algebraMap L E)),
    fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, ?_⟩
  intro j a hn hz
  exact hn ((congrArg (algebraMap L E) hz).trans (map_zero _))

#print axioms firstField
#print axioms firstFieldRows
end Q484.Crystal.NeroFirstCopy
