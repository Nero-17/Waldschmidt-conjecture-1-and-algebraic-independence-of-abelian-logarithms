import Q484.SingleCrystal.ManyPairConditionalReceive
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
    (left : BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial (MarkParam I J) K))
    (χ : (Fin (r) × β) → G → G →* Kˣ) (ζ : K) (q : (Fin (r) × β) → G → Fin d → ZMod N)



theorem manyPairAtlasReceive [Finite I] [Fintype J] [DecidableEq J]

    {ι : Type} (e : Fin d ≃ Q484.CrystalFull.Letter ι)
    (left₀ : BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    {F : Type} [NormedField F] [CharZero F] [IsUltrametricDist F]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (σ : K →+* F) (x : MarkParam I J → F)

    (dataW : StreamDirectionData I J K r d)
    (receiving : Prop)
    (hW : receiving → ∀ i, eval x (MvPolynomial.map σ (dataW.coeff i)) =
      σ (pureCoordinates r (Q484.JointCrystal.manyDirection ι K ∘ e) i))
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hraw : ∀ u i j, ‖σ (left₀ u i j)‖ ≤ B)
    (hleft : receiving → ∀ u i j, localPair B ε (σ (left₀ u i j))
      (eval x (MvPolynomial.map σ (left u i j))))
    (hχ : ∀ s, Function.Injective (χ s)) (hroot : ζ ^ N = 1)
    (hden : ((Fintype.card (Fin (r) × β → G) * (J₁ + full.card * (m-1)).factorial : ℕ) : ℝ) ≤ B) :
    let raw := singleLetters (RetainedBox full m J₁) (Subtype P) (fun _ => left₀)
      (jetRight χ q full J₁ J₀ (movingDirection β
        (fun v => pureCoordinates (r) (Q484.JointCrystal.manyDirection ι K ∘ e) v)) ζ P m)
    (∀ l i j, ‖σ (raw l i j)‖ ≤ B) ∧
    (receiving → ∀ l i j, localPair B ε (σ (raw l i j))
      (eval x (MvPolynomial.map σ (modelReplacement P full m J₁ J₀ (fun _ => left)
        dataW.coeff χ ζ q l i j)))) := by

  exact manyPairConditionalReceive P full m J₁ J₀ (fun _ => left) χ ζ q e
    (fun _ => left₀) p σ (RingHom.id F) x dataW receiving hW hB hε
    (fun _ => hraw) (fun hr _ => hleft hr) hχ hroot hden

#print axioms manyPairAtlasReceive
end
end Q484.CompareFull

