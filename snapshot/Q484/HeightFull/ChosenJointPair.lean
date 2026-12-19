import Q484.HeightFull.ChosenGridDirection
import Q484.SignedFull.SingleJointChart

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


theorem chosenJointPair [Finite I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (left₀ : (Fin (2*r) × β) → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    {F : Type} [NormedField F] [CharZero F] (σ : K →ₐ[ℚ] F) (z : MarkParam I J → F)
    (hf : aeval (projectMarks z) f = 0)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hleft : ∀ s u i j, localPair B ε (σ (left₀ s u i j))
      (eval z (MvPolynomial.map σ.toRingHom (chartSubstitution row col scale idx (left s u i j)))))
    (hright : ∀ t i j, ‖σ (jetRight χ q full J₁ J₀ (movingDirection β
      (fun v => pureCoordinates (2*r) (direction I J K) (e ∘ v))) ζ P m t i j)‖ ≤ B)
    (l : SingleAlphabet (Fin (2*r) × β) d m)
    (i j : Subtype P × ((RetainedBox full m J₁ × (Fin (2*r) × β → G)) × (Fin (2*r) × β → JetIndex d J₀))) :
    localPair B ε (σ (singleLetters (RetainedBox full m J₁) (Subtype P) left₀
      (jetRight χ q full J₁ J₀ (movingDirection β
        (fun v => pureCoordinates (2*r) (direction I J K) (e ∘ v))) ζ P m) l i j))
      (eval z (MvPolynomial.map σ.toRingHom (singleJointChart P full m J₁ J₀ left
        (fun v => coefficients row col r f a K (e ∘ v)) χ ζ q row col scale idx l i j))) :=
  singlePair P full m J₁ J₀ (fun s u => (left s u).map (chartSubstitution row col scale idx))
    (fun v => coefficients row col r f a K (e ∘ v)) χ ζ q left₀
    (fun v => pureCoordinates (2*r) (direction I J K) (e ∘ v))
    σ.toRingHom z hB hε hleft (chosenGridDirection_pair e row col r f a σ z hf) hright l i j

#print axioms chosenJointPair
end
end Q484.CompareFull

