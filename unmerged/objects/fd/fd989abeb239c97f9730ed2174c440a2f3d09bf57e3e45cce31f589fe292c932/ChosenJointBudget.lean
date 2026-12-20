import Q484.HeightFull.ChosenModelIdeal
import Q484.HeightFull.ChosenJointDegree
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
theorem chosenJointBudget [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    {L : ℕ} {E : Ideal (𝓞 K)} {cost small : ℝ}
    (hleft : ∀ s u i j, (chartSubstitution row col scale idx (left s u i j)).totalDegree ≤ L)
    (he : E ≠ ⊥) (hcost : normalizedLogNorm E ≤ cost)
    (hl : ∀ s u i j, gridIdealClear E (chartSubstitution row col scale idx (left s u i j)))
    (hroot : ζ ^ N = 1)
    (hden : Real.log ((Fintype.card (Fin (2*r) × β → G) * (J₁ + full.card * (m-1)).factorial : ℕ) : ℝ) ≤ small * Real.log 2) :
    let T := J₁ + full.card * (m-1)
    let n := Fintype.card (Fin (2*r) × β → G) * (gridDenominator row col r f a)^T * T.factorial
    let den := E * Ideal.span {(n : 𝓞 K)}
    let letters := singleJointChart P full m J₁ J₀ left
      (fun v => coefficients row col r f a K (e ∘ v)) χ ζ q row col scale idx
    den ≠ ⊥ ∧
    normalizedLogNorm den ≤ cost + (small * Real.log 2 + T * Real.log (gridDenominator row col r f a : ℝ)) ∧
    (∀ l i j, (letters l i j).totalDegree ≤ max L (T * fixedDegree row col r f a)) ∧
    ∀ l i j, gridIdealClear den (letters l i j) := by
  intro T n den letters
  have hc : 0 < gridDenominator row col r f a := (fixed_grid_denominator row col r f a).choose_spec.1
  obtain ⟨hn,hlog,hclear⟩ := chosenModelIdeal P full m J₁ J₀
    (fun s u => (left s u).map (chartSubstitution row col scale idx))
    (fun v => coefficients row col r f a K (e ∘ v)) χ ζ q hc he hl
    (chosenMarkedDen (K:=K) row col r f a e) hroot
  refine ⟨hn,?_,chosenJointDegree P full m J₁ J₀ left χ ζ q row col scale idx e f a hleft,hclear⟩
  change normalizedLogNorm den = normalizedLogNorm E + Real.log (n:ℝ) at hlog
  rw [hlog]
  apply add_le_add hcost
  unfold n
  rw [mul_right_comm,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),Nat.cast_pow,Real.log_pow]
  exact add_le_add hden le_rfl

#print axioms chosenJointBudget
end
end Q484.CompareFull
