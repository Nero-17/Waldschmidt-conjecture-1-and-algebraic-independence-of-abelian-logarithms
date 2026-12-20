import Q484.HeightFull.ChosenJointBudget
import Q484.HeightFull.ChosenJointMass
namespace Q484.CompareFull
open Q484.Tensor Q484.Readout
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Signed Q484.Height MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

variable {r d N : ℕ} [NeZero N] {β G K Vars I J : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin (2*r)) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ (Fin (2*r) → β))) (m J₁ J₀ : ℕ)
    (left : (Fin (2*r) × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (χ : (Fin (2*r) × β) → G → G →* Kˣ) (ζ : K) (q : (Fin (2*r) × β) → G → Fin d → ZMod N)
    (row col : J → I) (scale : ℕ) (idx : Vars → Option (MarkIndex I J))


local notation "Rows" => Subtype P × ((RetainedBox full m J₁ × (Fin (2*r) × β → G)) × (Fin (2*r) × β → JetIndex d J₀))
open scoped NumberField
theorem chosenJointPrice [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    {L : ℕ} {E : Ideal (𝓞 K)} {cost small : ℝ}
    (hleft : ∀ s u i j, (chartSubstitution row col scale idx (left s u i j)).totalDegree ≤ L)
    (he : E ≠ ⊥) (hcost : normalizedLogNorm E ≤ cost)
    (hl : ∀ s u i j, gridIdealClear E (chartSubstitution row col scale idx (left s u i j)))
    (hroot : ζ ^ N = 1)
    (hden : Real.log ((Fintype.card (Fin (2*r) × β → G) * (J₁ + full.card * (m-1)).factorial : ℕ) : ℝ) ≤ small * Real.log 2) 
    (hχ : ∀ s, Function.Injective (χ s)) {B : ℝ} (hB : 0 ≤ B)
    (hmass : ∀ (σ : K →ₐ[ℚ] ℂ) s u i,
      ∑ j, nodeMass σ 1 (chartSubstitution row col scale idx (left s u i j)) ≤ B) :
    let T := J₁ + full.card * (m-1)
    let n := Fintype.card (Fin (2*r) × β → G) * (gridDenominator row col r f a)^T * T.factorial
    let den := E * Ideal.span {(n : 𝓞 K)}
    let letters := singleJointChart P full m J₁ J₀ left
      (fun v => coefficients row col r f a K (e ∘ v)) χ ζ q row col scale idx
    let D := max L ((J₁ + full.card*(m-1))*fixedDegree row col r f a)
    let C₀ := globalMass Finset.univ (fun w : Word I J r =>
      nodeMass (Algebra.ofId ℚ ℂ) 1 (coefficients row col r f a ℚ w))
    let b := max 1 (C₀ * ((D+1:ℕ):ℝ)^fixedDegree row col r f a)
    let right := (1 + Fintype.card ↥(allSelections (Fin (2*r)) (β × Fin d)) *
          (Fintype.card (↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ (Fin (2*r) → β)) : ℝ) *
          b * (1 + J₀ : ℝ)^Fintype.card (Fin (2*r) × β)) ^ (J₁ + full.card * (m-1))
    let Y := Subtype P × ((RetainedBox full m J₁ × (Fin (2*r) × β → G)) × (Fin (2*r) × β → JetIndex d J₀))
    den ≠ ⊥ ∧
    normalizedLogNorm den ≤ cost + (small * Real.log 2 + T * Real.log (gridDenominator row col r f a : ℝ)) ∧
    (∀ l i j, (letters l i j).totalDegree ≤ D) ∧
    (∀ l i j, gridIdealClear den (letters l i j)) ∧
    ∀ (σ : K →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass σ 1 (letters l i j) ≤
      Fintype.card Y * (gridMassFactor (MarkParam I J) D * max (B * ((D+1:ℕ):ℝ)^L) right) := by
  obtain ⟨hne,hbudget,hdeg,hclear⟩ := chosenJointBudget P full m J₁ J₀ left χ ζ q
    row col scale idx e f a hleft he hcost hl hroot hden
  exact ⟨hne,hbudget,hdeg,hclear,fun σ =>
    chosenJointMass P full m J₁ J₀ left χ ζ q row col scale idx e f a hleft hχ hroot σ hB (hmass σ)⟩

#print axioms chosenJointPrice
end
end Q484.CompareFull
