import Q484.JointCrystal.Entry75JinReceive
import Q484.Katz.Entry77LeftLocal
import Q484.SingleCrystal.StreamVariableReceive
import Q484.SingleCrystal.StreamPureReceive

import Q484.HeightFull.ChosenDirectJointPrice
import Q484.HeightFull.ChosenDirectReceive
namespace Q484.CompareFull
open Q484.Tensor Q484.Readout
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Signed Q484.Height MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

variable {r d N : ℕ} [NeZero N] {β G K I J : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin (r)) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin (r)) (β × Fin d))ᶜ) ⊕ (Fin (r) → β))) (m J₁ J₀ : ℕ)
    {W : Type} [Nonempty W] (left : W → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial (MarkParam I J) K))
    (χ : (Fin (r) × β) → G → G →* Kˣ) (ζ : K) (q : (Fin (r) × β) → G → Fin d → ZMod N)



local notation "Rows" => Subtype P × ((RetainedBox full m J₁ × (Fin (r) × β → G)) × (Fin (r) × β → JetIndex d J₀))
open scoped NumberField
theorem entry75JinPrice [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

    {ι κ : Type} (e : Fin d ≃ Q484.Crystal.Col ι κ)
    (raw : BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (corr : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (Z : SingleAlphabet (Fin (r) × β) d m → Matrix Rows Rows K)
    (hZ : ∀ l, Z l = singleLetters (RetainedBox full m J₁) (Subtype P) (fun _ u => raw u * corr)
      (jetRight χ q full J₁ J₀ (movingDirection β
        (fun v => pureCoordinates (r) (Q484.JointCrystal.jetDirection ι κ K ∘ e) v)) ζ P m) l)
    {F : W → Type} [∀ w, NormedField (F w)] [∀ w, CharZero (F w)] [∀ w, IsUltrametricDist (F w)]
    (p : ℕ) [Fact p.Prime] [∀ w, NormedAlgebra ℚ_[p] (F w)]
    (embed : ∀ w, K →+* F w) {A : Type} [Field A] [CharZero A] (incl : ∀ w, A →+* F w) (z : MarkParam I J → A)

    (dataW : StreamDirectionData I J K r d)
    (receiving : Prop) (hW : receiving → ∀ w i, eval (incl w ∘ z) (MvPolynomial.map (embed w) (dataW.coeff i)) =
      embed w (pureCoordinates r (Q484.JointCrystal.jetDirection ι κ K ∘ e) i))
    {M prec : ℝ}
    (hpair : ∀ w u i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*prec)) (embed w ((raw u * corr) i j))
      (eval (incl w ∘ z) (MvPolynomial.map (embed w) (left w u i j))))
    (hM : ((Fintype.card (Fin (r) × β → G) * (J₁ + full.card * (m-1)).factorial : ℕ) : ℝ) ≤ (2:ℝ)^M)
    {L : ℕ} {E : Ideal (𝓞 K)} {cost small : ℝ}
    (hleft : ∀ s u i j, (left s u i j).totalDegree ≤ L)
    (he : E ≠ ⊥) (hcost : normalizedLogNorm E ≤ cost)
    (hl : ∀ s u i j, gridIdealClear E (left s u i j))
    (hroot : ζ ^ N = 1)
    (hden : Real.log ((Fintype.card (Fin (r) × β → G) * (J₁ + full.card * (m-1)).factorial : ℕ) : ℝ) ≤ small * Real.log 2) 
    (hχ : ∀ s, Function.Injective (χ s)) {B : ℝ} (hB : 0 ≤ B)
    (hmass : ∀ (σ : K →ₐ[ℚ] ℂ) s u i,
      ∑ j, nodeMass σ 1 (left s u i j) ≤ B) :
    let T := J₁ + full.card * (m-1)
    let n := Fintype.card (Fin (r) × β → G) * (dataW.denominator)^T * T.factorial
    let den := E * Ideal.span {(n : 𝓞 K)}
    let letters := fun w => modelReplacement P full m J₁ J₀ (fun _ => left w)
      dataW.coeff χ ζ q
    let D := max L ((J₁ + full.card*(m-1))*dataW.degree)
    let b : ℝ := max 1 (dataW.mass * ((D+1:ℕ):ℝ)^dataW.degree)
    let right := (1 + Fintype.card ↥(allSelections (Fin (r)) (β × Fin d)) *
          (Fintype.card (↥((fullSelectionIndices (Fin (r)) (β × Fin d))ᶜ) ⊕ (Fin (r) → β)) : ℝ) *
          b * (1 + J₀ : ℝ)^Fintype.card (Fin (r) × β)) ^ (J₁ + full.card * (m-1))
    let Y := Subtype P × ((RetainedBox full m J₁ × (Fin (r) × β → G)) × (Fin (r) × β → JetIndex d J₀))
    den ≠ ⊥ ∧
    normalizedLogNorm den ≤ cost + (small * Real.log 2 + T * Real.log (dataW.denominator : ℝ)) ∧
    (∀ w l i j, (letters w l i j).totalDegree ≤ D) ∧
    (∀ w l i j, gridIdealClear den (letters w l i j)) ∧
    (∀ w (σ : K →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass σ 1 (letters w l i j) ≤
      Fintype.card Y * (gridMassFactor (MarkParam I J) D * max (B * ((D+1:ℕ):ℝ)^L) right)) ∧
    (∀ w l i j, ‖embed w (Z l i j)‖ ≤ (2:ℝ)^M) ∧
    (receiving → ∀ w l i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*prec)) (embed w (Z l i j))
      (eval (incl w ∘ z) (MvPolynomial.map (embed w) (letters w l i j)))) := by
  intro T n den letters D b right Y
  have price (w : W) := manyVariableJointPrice P full m J₁ J₀ (fun _ => left w) χ ζ q dataW (fun _ => hleft w) he hcost (fun _ => hl w) hroot hden hχ hB (fun σ _ => hmass σ w)
  let w₀ : W := Classical.arbitrary W
  refine ⟨(price w₀).1, (price w₀).2.1, fun w => (price w).2.2.1,
    fun w => (price w).2.2.2.1, fun w => (price w).2.2.2.2, ?_, ?_⟩
  · intro w l i j
    rw [hZ]
    refine Q484.Katz.entry77RawNorm P full m J₁ J₀ _ _ (embed w) (by positivity) ?_ ?_ l i j
    · exact fun _ u a b => (hpair w u a b).1
    · exact fun t a b => (jinPureJetRightReceive p (embed w) e χ q full J₁ J₀ ζ P m hχ hroot t a b).trans hM
  intro hrx w l i j
  rw [hZ]
  exact (entry75JinReceive P full m J₁ J₀ (fun _ => left w) χ ζ q e
    (fun _ u => raw u * corr) p (embed w) (incl w) z dataW receiving (fun h => hW h w) (by positivity) (by positivity)
    (fun _ u a b => (hpair w u a b).1) (fun _ _ => hpair w) hχ hroot hM l i j).2 hrx

#print axioms entry75JinPrice
end
end Q484.CompareFull




