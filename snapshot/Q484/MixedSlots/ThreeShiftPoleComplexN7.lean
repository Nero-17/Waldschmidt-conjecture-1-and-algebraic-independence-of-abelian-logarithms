import Q484.MixedSlots.ThreeShiftComplexOutsideN7
import Q484.MixedSlots.ThreeShiftPoleDenN7

namespace Q484.MixedSlots
open Q484.ChartPhysical Q484.Crystal
open scoped PeriodPair Classical

theorem threeShiftPoleComplexN7 {I G : Type} [Fintype I] [Fintype G]
    {E : I → Type} [∀ i, AddCommGroup (E i)]
    (L : I → PeriodPair) (q : ∀ i, ℂ →+ E i)
    (ker : ∀ i z, q i z = 0 ↔ z ∈ (L i).lattice)
    (K : I → Set ℂ) (hK : ∀ i, IsCompact (K i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N → ∀ δ : I → ℝ, (∀ i, 0 < δ i) →
      ∀ (a : ∀ i, E i) (y : ∀ i, G → E i) (hit : ∀ i, E i → Prop),
      (∀ i t, hit i t ↔ ∃ u : ℂ, q i u = t - a i ∧ ‖u‖ ≤ δ i / (3*N)) →
      ∀ g : G, g ∉ (Finset.univ.filter fun x => ∃ i, hit i (y i x)) →
      ∀ i, ∀ z ∈ K i, q i z = y i g - a i →
        ‖℘[L i] z‖ ≤ C / (min (δ i) 1 / (3*N))^2 ∧
        ‖℘'[L i] z‖ ≤ C / (min (δ i) 1 / (3*N))^3 := by
  choose c hc bound using fun i => threeShiftComplexOutside_expN7
    (L i) (q i) (ker i) (K i) (hK i)
  refine ⟨∑ i, c i, Finset.sum_nonneg (fun i _ => hc i), ?_⟩
  intro N hn δ hd a y hit hh g hg i z hz he
  have miss : ¬ ∃ u : ℂ, q i u = y i g - a i ∧ ‖u‖ ≤ min (δ i) 1 / (3*N) := by
    rintro ⟨u,hu,hle⟩
    apply hg
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, (hh i _).mpr ⟨u,hu,?_⟩⟩
    exact hle.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
  have h := (bound i N hn _ (lt_min (hd i) zero_lt_one) (min_le_right _ _)
    (a i) (y i g) miss z hz he).2
  have hi : c i ≤ ∑ j, c j :=
    Finset.single_le_sum (f := c) (fun j _ => hc j) (Finset.mem_univ i)
  have hp := hd i
  exact ⟨h.1.trans (div_le_div_of_nonneg_right hi (by positivity)),
    h.2.trans (div_le_div_of_nonneg_right hi (by positivity))⟩

#print axioms threeShiftPoleComplexN7
end Q484.MixedSlots
