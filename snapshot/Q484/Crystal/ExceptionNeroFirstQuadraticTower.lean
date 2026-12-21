import Q484.Crystal.ExceptionNeroFirstQuadratic

namespace Q484.Crystal.NeroFirstCopy

theorem firstQuadraticTower {F K : Type} [Field F] [NumberField F] [Algebra F ℂ]
    [Field K] (w : F) (hw : w^2 = -3) (σ : F →+* K) :
    let L := IntermediateField.adjoin ℚ ({w} : Set F)
    ∃ (_ : NumberField L) (_ : Algebra L ℂ) (_ : IsScalarTower L F ℂ)
      (_ : Algebra L K) (w₀ : L) (bar : L ≃+* L),
      (∀ x, bar (bar x) = x) ∧ bar w₀ = -w₀ ∧ w₀^2 = -3 ∧
      (∀ x : L, ∃ r s : ℚ, x = (r:L)+s*w₀) ∧
      algebraMap L F w₀ = w ∧ algebraMap L ℂ w₀ = algebraMap F ℂ w ∧
      algebraMap L K w₀ = σ w ∧ (∀ z, σ (algebraMap L F z) = algebraMap L K z) := by
  intro L
  obtain ⟨nf,w₀,bar,eq,hb,hc,hs,basis⟩ := firstQuadratic w hw
  letI : Algebra L ℂ := ((algebraMap F ℂ).comp (algebraMap L F)).toAlgebra
  letI : Algebra L K := (σ.comp (algebraMap L F)).toAlgebra
  have tower : IsScalarTower L F ℂ := by
    constructor
    intro x y z
    exact smul_assoc (x : F) y z
  exact ⟨nf,inferInstance,tower,inferInstance,w₀,bar,hb,hc,hs,basis,eq,
    congrArg (algebraMap F ℂ) eq,congrArg σ eq,fun _ => rfl⟩

#print axioms firstQuadraticTower
end Q484.Crystal.NeroFirstCopy
