import Q484.Compression.FullStationDefs
import Q484.Compression.AssembleBox
noncomputable section
namespace Q484.Compression
open Q484.Smooth Q484.Tensor Q484.Readout
open scoped Kronecker Classical
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}

namespace BoxInputs
variable {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)



def occurrenceAB (index : Ξ → Ξ) : BoxInputs Ξ X D κ W k m J d₀ N full q :=
  { u with letter := u.letter ∘ index, x := u.x ∘ index }

private theorem occurrencePart1AB (index : Ξ → Ξ) (j : Ξ) :
    (u.occurrenceAB index).data.1 j = u.data.1 (index j) := by
  rfl

private theorem cosetAtCongrAB {T A B J W : Type}
    {M M' : T → A → Matrix (J × (B × W)) (J × (B × W)) ℂ}
    {i i' : T} (h : M i = M' i') :
    cosetLetter M i = cosetLetter M' i' := by
  funext ad
  unfold cosetLetter
  rw [h]

private theorem occurrencePart2AB (index : Ξ → Ξ) (j : Ξ) :
    (u.occurrenceAB index).data.2.1 j = u.data.2.1 (index j) := by
  dsimp only [data]
  refine cosetAtCongrAB (T := Ξ) (A := ↥full → AddChar (faceBox (fun i => N * q i)) ℂ)
    (B := ↥full → D) (J := JetIndex (fullᶜ).card J) (W := W × (Fin k → Fin N))
    (i := j) (i' := index j) ?_
  funext φ
  apply Finset.sum_congr
  · rfl
  · intro p _
    rfl

private theorem occurrencePart3AB (index : Ξ → Ξ) (j : Ξ) :
    (u.occurrenceAB index).data.2.2 j = u.data.2.2 (index j) := by
  rfl

theorem occurrenceDataAB (index : Ξ → Ξ) (j : Ξ) :
    (u.occurrenceAB index).data.1 j = u.data.1 (index j) ∧
    (u.occurrenceAB index).data.2.1 j = u.data.2.1 (index j) ∧
    (u.occurrenceAB index).data.2.2 j = u.data.2.2 (index j) :=
  ⟨occurrencePart1AB u index j,occurrencePart2AB u index j,occurrencePart3AB u index j⟩

theorem occurrenceStationAB {r s : ℕ} {F : Type}
    (f : (Fin r → Fin N) ↪ F)
    (A : Matrix (W × (Fin k → Fin N)) F ℂ)
    (D₀ : Matrix F (W × (Fin k → Fin N)) ℂ)
    (x : ℝ) (t : Fin (r*s) × Bool) (w : ℕ → ℂ) (v : ℕ → ℤ)
    (index : Ξ → Ξ) (j : Ξ)
    (h : u.letter (index j) = Sum.inl (fullWaveStation (m := r) (s := s) f A D₀ x t w v)) :
    (u.occurrenceAB index).letter j =
      Sum.inl (A.submatrix id f * fullTranslation (m := r) (s := s) N x t w v * D₀.submatrix f id) ∧
    (u.occurrenceAB index).data.1 j = u.data.1 (index j) ∧
    (u.occurrenceAB index).data.2.1 j = u.data.2.1 (index j) ∧
    (u.occurrenceAB index).data.2.2 j = u.data.2.2 (index j) :=
  by
    refine ⟨?_,occurrenceDataAB u index j⟩
    have hl : (u.occurrenceAB index).letter j = u.letter (index j) := rfl
    exact hl.trans h
end BoxInputs
end Q484.Compression
end
