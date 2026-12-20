import Q484.CompareFull.ModelDegree
import Q484.HeightGrid.Degree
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


theorem chosenJointDegree [Finite I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    {L : ℕ} (hleft : ∀ s u i j, (chartSubstitution row col scale idx (left s u i j)).totalDegree ≤ L)
    (l : SingleAlphabet (Fin (2*r) × β) d m)
    (i j : Subtype P × ((RetainedBox full m J₁ × (Fin (2*r) × β → G)) × (Fin (2*r) × β → JetIndex d J₀))) :
    (singleJointChart P full m J₁ J₀ left
      (fun v => coefficients row col r f a K (e ∘ v)) χ ζ q row col scale idx l i j).totalDegree ≤
      max L ((J₁ + full.card*(m-1))*fixedDegree row col r f a) := by
  refine modelReplacement_degree_max P full m J₁ J₀
    (fun s u => (left s u).map (chartSubstitution row col scale idx))
    (fun v => coefficients row col r f a K (e ∘ v)) χ ζ q hleft ?_ l i j
  intro v
  have h := coefficients_degree row col r f a (RingHom.id K) (e ∘ v)
  simp only [totalDegree, support_map_of_injective _ (RingHom.id K).injective] at h
  exact h

#print axioms chosenJointDegree
end
end Q484.CompareFull
