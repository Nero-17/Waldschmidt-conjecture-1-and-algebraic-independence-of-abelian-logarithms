import Q484.Tensor.Rank
import Q484.Upper.OrbitFiber
namespace Q484.JointCrystal
open Q484.Upper
open Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem pairOrbitFeeN7 {K Ξ X : Type} [Field K] [Fintype X] [DecidableEq X]
    {m₂ k₁ s : ℕ}
    (Z Znew : Ξ → Matrix X X K) (ψ : K →+* ℂ)
    (encode : Fin s × Bool → ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) → Ξ)
    (Y A I : Type) [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I]
    (U r₁ : ℕ) (x bound B₁ b₁ α : ℝ)
    (extra : ℕ)
    (changeRank : ∀ t l, boundedLetter m₂ l →
      let j := encode t l
      ((Znew j).map ψ - (Z j).map ψ).rank ≤ extra)
    (reserve :
    let n := k₁ * (3 * 2^k₁)
      ∃ (U₀ : Ξ → Matrix X X ℂ) (M : Ξ → A → Matrix Y Y ℂ)
        (cost rankCost : Ξ → ℕ) (err fee : ℕ),
      (∀ t l, boundedLetter m₂ l →
        let j := encode t l
        ∃ L E : Matrix X X ℂ, (Z j).map ψ = U₀ j + L + E ∧
          L.rank ≤ rankCost j ∧ (∀ a b, ‖U₀ j a b‖ ≤ b₁) ∧ ∀ a b, ‖E a b‖ ≤ α) ∧
      (∃ i : Matrix ((Y × A) × I) X ℂ, ∃ p : Matrix X ((Y × A) × I) ℂ, p * i = 1 ∧
        (∀ a b, ‖i a b‖ ≤ bound) ∧ (∀ a b, ‖p a b‖ ≤ bound) ∧
        ∀ w : List Ξ, (i * (w.map U₀).prod * p -
          repeatedBlock I (Matrix.blockDiagonal (fun a => (w.map fun l => M l a).prod))).rank ≤
          (if w.isEmpty then Fintype.card ((Y × A) × I) - Fintype.card X else 0) +
            (w.map cost).sum) ∧
      (∀ j a i l, ‖M j a i l‖ ≤ B₁) ∧
      (∀ t l, boundedLetter m₂ l →
        rankCost (encode t l) ≤ err ∧ cost (encode t l) ≤ fee) ∧
      n * (err + extra + fee) ≤ 2^(U^2) ∧
      ((r₁ + (waveIndices x).card * (n * (err + extra + fee)) : ℕ):ℝ) ≤
        (Fintype.card A:ℝ)*Fintype.card I*Fintype.card Y*((U:ℝ)^500)⁻¹) :
    OrbitFiber (m₂ := m₂) Znew ψ encode Y A I U r₁ x bound B₁ b₁ α := by
  obtain ⟨U₀, M, cost, rankCost, err, fee, splitOld, grid, hM, costs, total, wave⟩ := reserve
  refine ⟨U₀, M, cost, fun j => rankCost j + extra, err + extra, fee,
    ?_, grid, hM, ?_, total, wave⟩
  · intro t l hl
    let j := encode t l
    obtain ⟨L, E, he, hL, hU, hE⟩ := splitOld t l hl
    let D := (Znew j).map ψ - (Z j).map ψ
    refine ⟨L + D, E, ?_, ?_, hU, hE⟩
    · change (Znew j).map ψ = U₀ j + (L + D) + E
      have eq : (Z j).map ψ = U₀ j + L + E := he
      unfold D
      rw [eq]
      abel
    · exact (Q484.Tensor.rankSumBound L D).trans (Nat.add_le_add hL (changeRank t l hl))
  · intro t l hl
    exact ⟨Nat.add_le_add_right (costs t l hl).1 extra, (costs t l hl).2⟩

#print axioms pairOrbitFeeN7
end Q484.JointCrystal

