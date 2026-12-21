import Q484.HeightFull.ChosenJointPrice
import Q484.HeightFull.ChosenJointReceive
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
    {W : Type} [Nonempty W] (left : W → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (χ : (Fin (2*r) × β) → G → G →* Kˣ) (ζ : K) (q : (Fin (2*r) × β) → G → Fin d → ZMod N)
    (row col : J → I) (scale : ℕ) (idx : Vars → Option (MarkIndex I J))


local notation "Rows" => Subtype P × ((RetainedBox full m J₁ × (Fin (2*r) × β → G)) × (Fin (2*r) × β → JetIndex d J₀))
open scoped NumberField
theorem chosenStreamPrice [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (raw : BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (corr : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (Z : SingleAlphabet (Fin (2*r) × β) d m → Matrix Rows Rows K)
    (hZ : ∀ l, Z l = singleLetters (RetainedBox full m J₁) (Subtype P) (fun _ u => raw u * corr)
      (jetRight χ q full J₁ J₀ (movingDirection β
        (fun v => pureCoordinates (2*r) (direction I J K) (e ∘ v))) ζ P m) l)
    {F : W → Type} [∀ w, NormedField (F w)] [∀ w, CharZero (F w)] [∀ w, IsUltrametricDist (F w)]
    (p : ℕ) [Fact p.Prime] [∀ w, NormedAlgebra ℚ_[p] (F w)]
    (embed : ∀ w, K →+* F w) {A : Type} [Field A] [CharZero A] (incl : ∀ w, A →+* F w) (z : MarkParam I J → A)
    (hf : aeval (projectMarks z) f = 0)
    {M prec : ℝ}
    (hpair : ∀ w u i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*prec)) (embed w ((raw u * corr) i j))
      (eval (incl w ∘ z) (MvPolynomial.map (embed w) (chartSubstitution row col scale idx (left w u i j)))))
    (hM : ((Fintype.card (Fin (2*r) × β → G) * (J₁ + full.card * (m-1)).factorial : ℕ) : ℝ) ≤ (2:ℝ)^M)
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
    let letters := fun w => singleJointChart P full m J₁ J₀ (fun _ => left w)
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
    (∀ w l i j, (letters w l i j).totalDegree ≤ D) ∧
    (∀ w l i j, gridIdealClear den (letters w l i j)) ∧
    (∀ w (σ : K →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass σ 1 (letters w l i j) ≤
      Fintype.card Y * (gridMassFactor (MarkParam I J) D * max (B * ((D+1:ℕ):ℝ)^L) right)) ∧
    ∀ w l i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*prec)) (embed w (Z l i j))
      (eval (incl w ∘ z) (MvPolynomial.map (embed w) (letters w l i j))) := by
  intro T n den letters D C₀ b right Y
  have price (w : W) := chosenJointPrice P full m J₁ J₀ (fun _ => left w) χ ζ q row col scale idx
    e f a (fun _ => hleft w) he hcost (fun _ => hl w) hroot hden hχ hB (fun σ _ => hmass σ w)
  let w₀ : W := Classical.arbitrary W
  refine ⟨(price w₀).1, (price w₀).2.1, fun w => (price w).2.2.1,
    fun w => (price w).2.2.2.1, fun w => (price w).2.2.2.2, ?_⟩
  intro w l i j
  rw [hZ]
  exact chosenJointReceive P full m J₁ J₀ (fun _ => left w) χ ζ q row col scale idx e f a
    (fun _ u => raw u * corr) p (embed w) (incl w) z hf (by positivity) (by positivity)
    (fun _ => hpair w) hχ hroot hM l i j

#print axioms chosenStreamPrice
end
end Q484.CompareFull

