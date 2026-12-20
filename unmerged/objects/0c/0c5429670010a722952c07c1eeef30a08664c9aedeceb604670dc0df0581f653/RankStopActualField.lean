import Q484.HeightFull.RankStopWaveField
namespace Q484.Height
open Q484.Upper Filter NumberField Q484.Division
open scoped Classical
variable {L K : Type} [Field L] [NumberField L] [Algebra L ℂ] [Field K] [Algebra L K]

theorem rankStopActualField (imag : L) (himag : algebraMap L ℂ imag = Complex.I)
    (τK : K →ₐ[L] ℂ) (fields : ℕ → IntermediateField L K)
    [fin : ∀ t, FiniteDimensional L (fields t)] [normal : ∀ t, Normal L (fields t)]
    (seq : ℕ → ℕ) (eF : ℕ) :
    letI : ∀ t, NumberField (fields t) := fun t => towerNumberField L (fields t)
    letI : ∀ t, IsGalois L (fields t) := fun t => towerGalois L (fields t)
    letI : ∀ t, Fintype ((fields t) ≃ₐ[L] (fields t)) := fun t => Fintype.ofFinite _
    (∀ᶠ t in atTop, (Module.finrank ℚ (fields t) : ℝ) +
      Q484.Division.rootDiscr (fields t) ≤ (seq t : ℝ)^eF) →
    ∀ᶠ t in atTop,
      algebraMap L ℂ imag = Complex.I ∧
      (Module.finrank ℚ (fields t) : ℝ) + Q484.Division.rootDiscr (fields t) ≤
        1*(seq t : ℝ)^eF ∧
      (∀ a : L, ((τK.comp (fields t).val).restrictScalars ℚ)
        (algebraMap L (fields t) a) = algebraMap L ℂ a) ∧
      IsScalarTower ℚ L (fields t) ∧ IsGalois L (fields t) ∧
      FiniteDimensional L (fields t) := by
  letI : ∀ t, NumberField (fields t) := fun t => towerNumberField L (fields t)
  intro size
  letI : Algebra K ℂ := τK.toRingHom.toAlgebra
  letI : IsScalarTower L K ℂ := IsScalarTower.of_algebraMap_eq fun a => (τK.commutes a).symm
  filter_upwards [rankStopWaveField fields seq eF size] with t ht
  exact ⟨himag,ht.1,ht.2,inferInstance,towerGalois L (fields t),fin t⟩
#print axioms rankStopActualField
end Q484.Height
