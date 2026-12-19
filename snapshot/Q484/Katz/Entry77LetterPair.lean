import Q484.QuantFull.Letters
import Q484.Katz.Entry77ConditionalStream

namespace Q484.Katz
open Q484.Tensor Q484.Quant MvPolynomial

theorem entry77LetterPair {F K V X Ξ W T S : Type} [Field F] [NormedField K]
    [IsUltrametricDist K] {L : S → Type} [∀ v, NormedField (L v)]
    (σ : ∀ v, F →+* L v) (lift : ∀ v, L v →+* K)
    (iso : ∀ v a, ‖lift v a‖ = ‖a‖)
    (pt : ∀ v, V → L v) (raw : Ξ → Matrix X X F)
    (polyL : S → Ξ → Matrix X X (MvPolynomial V F))
    (s : Finset T) (c : S → Ξ → X → X → T → K)
    (words : S → Ξ → X → X → T → List W)
    (pureJet recvJet : W → K) (localM scale : ℝ)
    (unit : ∀ w, ‖pureJet w‖ ≤ 1)
    (bound : ∀ v z i j t, t ∈ s → ‖c v z i j t‖ ≤ (2:ℝ)^localM)
    (hr : ∀ v z i j, lift v (σ v (raw z i j)) =
      jetLetter s (c v z i j) (words v z i j) pureJet)
    (hp : ∀ v z i j, lift v (eval (pt v) (MvPolynomial.map (σ v) (polyL v z i j))) =
      jetLetter s (c v z i j) (words v z i j) recvJet) :
    (∀ v z i j, ‖σ v (raw z i j)‖ ≤ (2:ℝ)^localM) ∧
    (recvJet = pureJet → ∀ v z i j, localPair ((2:ℝ)^localM) ((2:ℝ)^(-40*scale))
      (σ v (raw z i j)) (eval (pt v) (MvPolynomial.map (σ v) (polyL v z i j)))) := by
  have h (v z i j) : ‖σ v (raw z i j)‖ ≤ (2:ℝ)^localM := by
    rw [← iso, hr]
    have same (w : W) : localPair 1 0 (pureJet w) (pureJet w) :=
      ⟨unit w,unit w,by simp⟩
    exact (jetLetterPair (H := (2:ℝ)^localM) le_rfl (by positivity) same s
      (c v z i j) (words v z i j) (bound v z i j)).1
  refine ⟨h, ?_⟩
  intro he v z i j
  have eq := (lift v).injective ((hp v z i j).trans (by rw [he, hr]))
  rw [eq]
  exact ⟨h v z i j,h v z i j,by rw [sub_self,norm_zero]; positivity⟩

#print axioms entry77LetterPair
end Q484.Katz

