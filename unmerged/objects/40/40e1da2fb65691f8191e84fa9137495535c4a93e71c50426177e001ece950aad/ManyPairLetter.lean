import Q484.SingleCrystal.StreamVariableJointPrice
import Q484.JointCrystal.ManyPairLetterPrice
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




theorem manyPairLetter [Fintype I] [Fintype J] [DecidableEq J]
    (dataW : StreamDirectionData I J K r d)
    {L : ℕ} (hleft : ∀ s u i j, (left s u i j).totalDegree ≤ L)
    (hχ : ∀ s, Function.Injective (χ s)) (hζ : ζ ^ N = 1)
    {B : ℝ} (hB : 0 ≤ B)
    (hmass : ∀ (σ : K →ₐ[ℚ] ℂ) s u i, ∑ j, nodeMass σ 1 (left s u i j) ≤ B)
    {R c z H : ℝ} (hP : 0 ≤ H) (hR : 8 ≤ R) (hr : c+8 ≤ z)
    (hb : B ≤ (2:ℝ)^(H*R^c))
    (hs : (Fintype.card ↥(allSelections (Fin r) (β × Fin d)):ℝ) ≤ (2:ℝ)^R)
    (ht : (Fintype.card (↥((fullSelectionIndices (Fin r) (β × Fin d))ᶜ) ⊕ (Fin r → β)):ℝ) ≤ (2:ℝ)^R)
    (hc : dataW.mass ≤ (2:ℝ)^R) (hf : (dataW.degree:ℝ) ≤ R)
    (hj : 1+(J₀:ℝ) ≤ (2:ℝ)^R) (hg : (Fintype.card (Fin r × β):ℝ) ≤ R)
    (hv : (Fintype.card (MarkParam I J):ℝ) ≤ R)
    (hT : ((J₁+full.card*(m-1):ℕ):ℝ) ≤ H*R^c) :
    let Y := Subtype P × ((RetainedBox full m J₁ × (Fin r × β → G)) × (Fin r × β → JetIndex d J₀))
    let deg := max L ((J₁+full.card*(m-1))*dataW.degree)
    let letters := modelReplacement P full m J₁ J₀ left dataW.coeff χ ζ q
    (Fintype.card Y:ℝ) ≤ (2:ℝ)^(H*R^c) →
    (deg:ℝ)+2 ≤ H*R^c → (deg:ℝ)+1 ≤ (2:ℝ)^R →
    (deg:ℝ) ≤ H*R^z ∧ (∀ l i j, (letters l i j).totalDegree ≤ deg) ∧
    ∀ (σ : K →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass σ 1 (letters l i j) ≤ (2:ℝ)^(H*R^z) := by
  intro Y deg letters hY hd hdeg
  obtain ⟨de,ma⟩ := Q484.JointCrystal.manyPairLetterPrice (MarkParam I J) (Fintype.card Y)
    L _ _ _ _ _ _ B _ R c z H hP hR hr hB hY hb hs ht hc hf hj hg hv hT hd hdeg
  refine ⟨de,manyVariableJointDegree P full m J₁ J₀ left χ ζ q dataW hleft,?_⟩
  intro σ l i
  exact (manyVariableJointMass P full m J₁ J₀ left χ ζ q dataW hleft hχ hζ σ hB
    (hmass σ) l i).trans ma

#print axioms manyPairLetter
end
end Q484.CompareFull
