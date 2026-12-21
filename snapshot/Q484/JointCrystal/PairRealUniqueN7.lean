import Q484.JointCrystal.PairRealScaleN7

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.Smooth Q484.FourierCut Matrix
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
open Q484.General Q484.Stopping Q484.Crystal Q484.Main Q484.Readout
open Q484.MovingCompare Q484.CompareFull Q484.Compression Q484.Corners
open Q484.Criterion Q484.Tensor Q484.Scales Q484.Upper Q484.Arch
open scoped Classical Fin.CommRing

theorem pairRealCharacterUniqueN7 {F : Type} [Field F] {d N : ℕ} [NeZero N]
    (ζ : F)
    {χ₀ χ₁ : Multiplicative (Fin d → ZMod N) → Multiplicative (Fin d → ZMod N) →* Fˣ}
    (h₀ : ∀ y z, (χ₀ y z : F) = ζ ^ (∑ i, y.toAdd i * z.toAdd i).val)
    (h₁ : ∀ y z, (χ₁ y z : F) = ζ ^ (∑ i, y.toAdd i * z.toAdd i).val) :
    χ₀ = χ₁ := by
  funext y
  apply MonoidHom.ext
  intro z
  exact Units.ext ((h₀ y z).trans (h₁ y z).symm)

theorem pairRealUniqueN7 {S F : Type} [Fintype S] [DecidableEq S] [Field F]
    {d r level : ℕ} (h : Fin d ≃ Q484.CrystalFull.Letter S) (τ : F →+* ℂ)
    {w₀ w₁ : ↥(allSelections (Fin (2*r)) ((Fin ⌈X level ^ 3⌉₊) × Fin d)) →
      ↥((fullSelectionIndices (Fin (2*r)) ((Fin ⌈X level ^ 3⌉₊) × Fin d))ᶜ) ⊕
      ((Fin (2*r)) → (Fin ⌈X level ^ 3⌉₊)) → F}
    (h₀ : ∀ ψ : F →+* ℂ, ∀ c j, ψ (w₀ c j) =
      expandMatrix (fullSelectionIndices (Fin (2*r)) ((Fin ⌈X level ^ 3⌉₊) × Fin d))
        (fullDirectionMatrix (Fin ⌈X level ^ 3⌉₊) (pureCoordinates (2*r) (manyDirection S ℂ ∘ h))) c j)
    (h₁ : ∀ ψ : F →+* ℂ, ∀ c j, ψ (w₁ c j) =
      expandMatrix (fullSelectionIndices (Fin (2*r)) ((Fin ⌈X level ^ 3⌉₊) × Fin d))
        (fullDirectionMatrix (Fin ⌈X level ^ 3⌉₊) (pureCoordinates (2*r) (manyDirection S ℂ ∘ h))) c j) :
    w₀ = w₁ := by
  funext c j
  exact τ.injective ((h₀ τ c j).trans (h₁ τ c j).symm)

#print axioms pairRealCharacterUniqueN7
#print axioms pairRealUniqueN7
end Q484.JointCrystal
