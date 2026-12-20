import Q484.SingleCrystal.StreamVariableReceive
import Q484.Katz.Entry77LeftLocal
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
    (left : (Fin (r) × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial (MarkParam I J) K))
    (χ : (Fin (r) × β) → G → G →* Kˣ) (ζ : K) (q : (Fin (r) × β) → G → Fin d → ZMod N)



theorem manyPairConditionalReceive [Finite I] [Fintype J] [DecidableEq J]

    {ι : Type} (e : Fin d ≃ Q484.CrystalFull.Letter ι)
    (left₀ : (Fin (r) × β) → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    {F : Type} [NormedField F] [CharZero F] [IsUltrametricDist F]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (σ : K →+* F) {E : Type} [Field E] [CharZero E] (incl : E →+* F) (z : MarkParam I J → E)

    (dataW : StreamDirectionData I J K r d)
    (receiving : Prop)
    (hW : receiving → ∀ i, eval (incl ∘ z) (MvPolynomial.map σ (dataW.coeff i)) =
      σ (pureCoordinates r (Q484.JointCrystal.manyDirection ι K ∘ e) i))
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hraw : ∀ s u i j, ‖σ (left₀ s u i j)‖ ≤ B)
    (hleft : receiving → ∀ s u i j, localPair B ε (σ (left₀ s u i j))
      (eval (incl ∘ z) (MvPolynomial.map σ (left s u i j))))
    (hχ : ∀ s, Function.Injective (χ s)) (hroot : ζ ^ N = 1)
    (hden : ((Fintype.card (Fin (r) × β → G) * (J₁ + full.card * (m-1)).factorial : ℕ) : ℝ) ≤ B) :
    let raw := singleLetters (RetainedBox full m J₁) (Subtype P) left₀
      (jetRight χ q full J₁ J₀ (movingDirection β
        (fun v => pureCoordinates (r) (Q484.JointCrystal.manyDirection ι K ∘ e) v)) ζ P m)
    (∀ l i j, ‖σ (raw l i j)‖ ≤ B) ∧
    (receiving → ∀ l i j, localPair B ε (σ (raw l i j))
      (eval (incl ∘ z) (MvPolynomial.map σ (modelReplacement P full m J₁ J₀ left
        dataW.coeff χ ζ q l i j)))) := by

  intro raw
  constructor
  · intro l i j
    exact Q484.Katz.entry77RawNorm P full m J₁ J₀ left₀ _ σ hB hraw
      (fun t a b => (manyPureJetRightReceive p σ e χ q full J₁ J₀ ζ P m hχ hroot t a b).trans hden) l i j
  · intro hr l i j
    exact manyVariableReceive P full m J₁ J₀ left χ ζ q e left₀ p σ incl z dataW
      (hW hr) hB hε (hleft hr) hχ hroot hden l i j

#print axioms manyPairConditionalReceive
end
end Q484.CompareFull
