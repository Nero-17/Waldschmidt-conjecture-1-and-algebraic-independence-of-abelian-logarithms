import Q484.HeightFull.RankStopMassCharacter
import Q484.Upper.Tower

namespace Q484.CompareFull.Split
open Q484.Height Q484.Upper Filter
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    {seq : ℕ → ℕ} {r : ℕ} [nz : ∀ i, NeZero (seq i^(2*r))]
    {fields : ℕ → IntermediateField L K}
    (roots : ∀ i, ZMod (seq i^(2*r)) ≃+ killedBy (seq i^(2*r)) (Additive (fields i)ˣ))

noncomputable def rankStopTowerChars (d : ℕ) (i : ℕ) :=
  rankStopMassCharacter (roots i) d

theorem rankStopTowerLaws [Algebra L ℂ] [fin : ∀ t, FiniteDimensional L (fields t)]
    (d : ℕ) (τK : K →ₐ[L] ℂ) {n : ℕ}
    (cop : ∀ᶠ i in atTop, n.Coprime (seq i^(2*r)))
    (he : ∀ᶠ i in atTop, (τK.comp (fields i).val) ((roots i 1).val.toMul : fields i) =
      Complex.exp (2 * Real.pi * Complex.I / (seq i^(2*r) : ℕ))) :
    ∀ᶠ i in atTop,
      let N := seq i^(2*r)
      let F := ↥(fields i)
      letI : NumberField F := towerNumberField L (fields i)
      let τ := (τK.comp (fields i).val).restrictScalars ℚ
      let ζ : F := (roots i 1).val.toMul
      n.Coprime N ∧ Function.Injective (rankStopTowerChars roots d i) ∧
      (∀ x y, (rankStopTowerChars roots d i x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) ∧
      τ ζ = ZMod.stdAddChar (1 : ZMod N) ∧ ζ^N = 1 := by
  filter_upwards [cop,he] with i hn hi
  letI : NumberField (fields i) := towerNumberField L (fields i)
  exact ⟨hn,rankStopMassCharacter_spec (roots i) d ((τK.comp (fields i).val).restrictScalars ℚ) hi⟩
#print axioms rankStopTowerLaws
end Q484.CompareFull.Split
