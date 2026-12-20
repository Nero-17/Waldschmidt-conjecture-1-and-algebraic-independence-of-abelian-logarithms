import Q484.Katz.Entry77LetterTruncated
namespace Q484.Katz
open Q484.Tensor Q484.Quant MvPolynomial

theorem entry77LetterError {F K V X Ξ W T S : Type} [Field F] [NormedField K]
    [IsUltrametricDist K] {L : S → Type} [∀ v, NormedField (L v)]
    (σ : ∀ v, F →+* L v) (lift : ∀ v, L v →+* K)
    (iso : ∀ v a, ‖lift v a‖ = ‖a‖)
    (pt : ∀ v, V → L v) (raw : Ξ → Matrix X X F)
    (polyL : S → Ξ → Matrix X X (MvPolynomial V F))
    (s : Finset T) (c : S → Ξ → X → X → T → K)
    (words : S → Ξ → X → X → T → List W)
    (pureJet recvJet : W → K) (cutJet : S → W → K) (localM scale : ℝ)
    (unit : ∀ w, ‖pureJet w‖ ≤ 1)
    (bound : ∀ v z i j t, t ∈ s → ‖c v z i j t‖ ≤ (2:ℝ)^localM)
    (hr : ∀ v z i j, lift v (σ v (raw z i j)) =
      jetLetter s (c v z i j) (words v z i j) pureJet)
    (δ : ℝ) (hd : 0 ≤ δ) (hprice : (2:ℝ)^localM * δ ≤ (2:ℝ)^(-40*scale))
    (hcut : ∀ v w, ‖recvJet w - cutJet v w‖ ≤ δ) (small : δ ≤ 1)
    (hp : ∀ v z i j, lift v (eval (pt v) (MvPolynomial.map (σ v) (polyL v z i j))) =
      jetLetter s (c v z i j) (words v z i j) (cutJet v)) :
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
  have close (w : W) : localPair 1 δ (pureJet w) (cutJet v w) := by
    have err : ‖pureJet w - cutJet v w‖ ≤ δ := he ▸ hcut v w
    refine ⟨unit w,?_,err⟩
    have e := IsUltrametricDist.norm_add_le_max (pureJet w) (cutJet v w - pureJet w)
    rw [add_sub_cancel, norm_sub_rev] at e
    exact e.trans (max_le (unit w) (err.trans small))
  have pair := jetLetterPair (H := (2:ℝ)^localM) hd (by positivity) close s
    (c v z i j) (words v z i j) (bound v z i j)
  refine ⟨h v z i j,?_,?_⟩
  · rw [← iso, hp]
    exact pair.2.1
  · rw [← iso, map_sub, hr, hp]
    exact pair.2.2.trans hprice

#print axioms entry77LetterError
end Q484.Katz


