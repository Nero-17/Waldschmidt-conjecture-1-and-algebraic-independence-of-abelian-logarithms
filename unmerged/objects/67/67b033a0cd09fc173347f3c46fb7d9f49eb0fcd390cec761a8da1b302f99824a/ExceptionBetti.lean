import Q484.Crystal.CM

namespace Q484.Crystal
variable {k K ι : Type} [Field k] [Field K] [Algebra k K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

private def bettiDescends (C : M₂) (F : Subfield K) : Subring M₂ where
  carrier := {X | ∃ Y ∈ cmMatrices F, C * X = Y * C}
  zero_mem' := ⟨0, (cmMatrices F).zero_mem, by simp⟩
  one_mem' := ⟨1, (cmMatrices F).one_mem, by simp⟩
  add_mem' := by
    rintro X Z ⟨Y,hy,h⟩ ⟨W,hw,g⟩
    exact ⟨Y+W, (cmMatrices F).add_mem hy hw, by rw [mul_add,add_mul,h,g]⟩
  neg_mem' := by
    rintro X ⟨Y,hy,h⟩
    exact ⟨-Y, (cmMatrices F).neg_mem hy, by rw [mul_neg,neg_mul,h]⟩
  mul_mem' := by
    rintro X Z ⟨Y,hy,h⟩ ⟨W,hw,g⟩
    exact ⟨Y*W, (cmMatrices F).mul_mem hy hw, by
      rw [← mul_assoc,h,mul_assoc,g,mul_assoc]⟩

/-- Change the CM eigenbasis to a simultaneous algebraic realization.
The rescaling itself need not be algebraic. -/
theorem exceptionBetti (k : Type) [Field k] [Algebra k K]
    {D : Type} [Ring D] (ρ : D →+* M₂) (E : Subring D) (j : D)
    (basis : ι → D) (A : ι → M₂)
    (generated : ∀ d, basis d ∈ Subring.closure (insert j (E : Set D)))
    (realize : ∀ d, A d = ρ (basis d))
    (descend : ∀ x ∈ E, ρ x ∈ cmMatrices (⊥ : IntermediateField k K).toSubfield)
    (diag : ∀ x ∈ E, ρ x 0 1 = 0 ∧ ρ x 1 0 = 0)
    {a b q : K} (hab : a ≠ b)
    (swap : ρ j * !![a, 0; 0, b] = !![b, 0; 0, a] * ρ j)
    (hq : q ∈ (⊥ : IntermediateField k K)) (hn : q ≠ 0)
    (square : ρ (j * j) = q • (1 : M₂)) :
    ∃ C : M₂, C.det ≠ 0 ∧ ∃ U : ι → M₂,
      (∀ d i l, U d i l ∈ Set.range (algebraMap k K)) ∧
      (∀ d, C * A d = U d * C) := by
  let F := (⊥ : IntermediateField k K).toSubfield
  let C : M₂ := !![1, 0; 0, ρ j 0 1]
  obtain ⟨h₀,h₁⟩ := cm_anti_diagonal (ρ j) hab swap
  rw [map_mul] at square
  have hp := congrArg (fun X : M₂ => X 0 0) square
  simp [Matrix.mul_apply, Fin.sum_univ_two, h₀] at hp
  have hu : ρ j 0 1 ≠ 0 := by
    intro he
    exact hn (by rw [← hp, he, zero_mul])
  refine ⟨C, by simpa [C, Matrix.det_fin_two] using hu, ?_⟩
  have incl : Subring.closure (insert j (E : Set D)) ≤ (bettiDescends C F).comap ρ := by
    apply Subring.closure_le.mpr
    intro x hx
    change ∃ Y ∈ cmMatrices F, C * ρ x = Y * C
    rcases hx with rfl | hx
    · refine ⟨!![0, 1; q, 0], ?_, ?_⟩
      · have hq' : q ∈ F := hq
        intro i l
        fin_cases i <;> fin_cases l <;> simp [hq']
      · ext i l
        fin_cases i <;> fin_cases l <;>
          simp [C, Matrix.mul_apply, Fin.sum_univ_two, h₀, h₁, hp]
    · refine ⟨ρ x, descend x hx, ?_⟩
      obtain ⟨h,h'⟩ := diag x hx
      ext i l
      fin_cases i <;> fin_cases l <;>
        simp [C, Matrix.mul_apply, Fin.sum_univ_two, h, h', mul_comm]
  have all : ∀ d, ∃ Y ∈ cmMatrices F, C * A d = Y * C := by
    intro d
    rw [realize]
    exact incl (generated d)
  choose U hu' he using all
  refine ⟨U, ?_, he⟩
  intro d i l
  exact (IntermediateField.mem_bot.mp (show U d i l ∈ (⊥ : IntermediateField k K)
    from (show ∀ r s, U d r s ∈ F from hu' d) i l))

#print axioms exceptionBetti
end Q484.Crystal
