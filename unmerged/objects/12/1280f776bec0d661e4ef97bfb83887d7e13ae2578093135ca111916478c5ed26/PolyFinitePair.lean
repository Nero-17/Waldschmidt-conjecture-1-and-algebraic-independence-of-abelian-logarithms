import Q484.MixedFull.PolyFiniteRate

namespace Q484.Mixed
open NumberField Q484.Local Q484.Division Q484.PositiveSection Q484.ReceivingFull MvPolynomial
open scoped Classical NumberField
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {F K I S V : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra K F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] {d J : ℕ}

theorem polyFinitePair (P Q : S → I → (Fin d → ℕ) → MvPolynomial V F)
    (bad : FinitePlace F → Finset I) (H B L D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (he : jointEnvelope (K := F) (fun z => ∃ u y, ∃ k : Fin d → ℕ, (∑ i, k i) ≤ J ∧
      ∃ m, (P u y k).coeff m = z) H)
    (hr : ∀ (w : ↥(receivingPlaces F place)) u i, i ∉ bad w.val → ∀ k, (∑ j, k j) ≤ J →
      ∀ m, ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
        ((P u i k).coeff m)‖ ≤ (2 : ℝ)^B)
    (he' : jointEnvelope (K := F) (fun z => ∃ u y, ∃ k : Fin d → ℕ, (∑ i, k i) ≤ J ∧
      ∃ m, (Q u y k).coeff m = z) L)
    (hr' : ∀ (w : ↥(receivingPlaces F place)) u i, i ∉ bad w.val → ∀ k, (∑ j, k j) ≤ J →
      ∀ m, ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
        ((Q u i k).coeff m)‖ ≤ (2 : ℝ)^D)
    (aa : InfinitePlace F → ℝ) :
    ∃ b f g : FinitePlace F → ℝ, (∀ v, 0 ≤ b v) ∧
      (∀ s, coefficientCost s b aa ≤ H / Real.log 2 + B + (L / Real.log 2 + D) +
        coefficientCost ∅ (fun _ => 0) aa) ∧
      (∀ v : ↥(IsDedekindDomain.primesOverFinset place (𝓞 F)),
        b (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
          receivingCost p (B + D) (FinitePlace.mk (vPrime (NeZero.ne place) v))) ∧
      (∀ v, f v * g v ≤ (2 : ℝ)^b v) ∧
      (∀ v u i, i ∉ bad v → ∀ k, (∑ j, k j) ≤ J → ∀ m, v ((P u i k).coeff m) ≤ f v) ∧
      (∀ v u i, i ∉ bad v → ∀ k, (∑ j, k j) ≤ J → ∀ m, v ((Q u i k).coeff m) ≤ g v) := by
  obtain ⟨b,hb,hc,hrb,hp⟩ := polyFiniteRate p place P bad H B hB he hr
  obtain ⟨c,hd,hdc,hrc,hq⟩ := polyFiniteRate p place Q bad L D hD he' hr'
  refine ⟨fun v => b v + c v,fun v => (2 : ℝ)^b v,fun v => (2 : ℝ)^c v,
    fun v => add_nonneg (hb v) (hd v),?_,?_,?_,hp,hq⟩
  · intro s
    have hcc := add_le_add (hc s) (hdc s)
    rw [← coefficientCost_add] at hcc
    simpa only [coefficientCost,zero_add,mul_zero,Finset.sum_const_zero,add_zero,Finset.sum_empty]
      using add_le_add hcc (le_refl (coefficientCost ∅ (fun _ => 0) aa))
  · intro v
    rw [hrb v,hrc v]
    simp only [receivingCost,mul_add,le_refl]
  · intro v
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]

end Q484.Mixed
