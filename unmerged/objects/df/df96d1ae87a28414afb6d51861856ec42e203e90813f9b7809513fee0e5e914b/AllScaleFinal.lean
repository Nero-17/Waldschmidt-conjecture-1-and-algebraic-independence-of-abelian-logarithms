import Q484.Unnumbered.AllScaleJoin
import Q484.Unnumbered.SampleSequence

namespace Q484.Tensor
open Filter Asymptotics Real

theorem sepAllScaleFinal {p : ℕ} (hp : p.Prime) :
    ∃ (q : ℕ → ℚ) (m : ℕ → ℕ), Tendsto (fun t => (m t : ℝ)) atTop atTop ∧
      (∀ t, (m t).Coprime p ∧ |4*π^2 - q t| < 1 / ((q t).den : ℝ)^2) ∧
      (∀ C : ℕ, ∀ᶠ t in atTop, 2 * (m t : ℝ)^C < (q t).den ∧
        (m t : ℝ)^C / 2^(m t) < 1 / (2*((q t).den : ℝ))) ∧
      ∀ (κ ι : Type) [Fintype κ] [DecidableEq κ] (C : ℕ)
        (grid : ℕ → Finset ℤ) (passes : ℕ → ℤ → ι → Prop)
        [∀ t, DecidablePred (fun z => ∃ i, passes t z i)],
        (∀ᶠ t in atTop, ∀ z ∈ grid t, z ≠ 0 → z ≠ 1 →
          z ≠ -((2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊) →
          ∀ i, passes t z i → Nonempty (SepProjected κ (m t) z
            ((2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1)
            ((m t : ℝ)^C / 2^(m t)))) →
        (fun t => ((grid t).filter fun z => ∃ i, passes t z i).card : ℕ → ℝ)
          =o[atTop] (fun t => (m t : ℝ)) := by
  obtain ⟨q,m,hm,hq,hcost⟩ := Q484.Unnumbered.sample_sequence hp
  refine ⟨q,m,hm,hq,hcost,?_⟩
  intro κ ι _ _ C grid passes _ hgeo
  refine sepAllScaleProjected hm grid passes q (fun t => (m t : ℝ)^C / 2^(m t))
    (Eventually.of_forall fun t => (hq t).2) (Eventually.of_forall fun t => by positivity)
    ?_ hgeo
  filter_upwards [hm.eventually (eventually_ge_atTop 1),
    hm.eventually (eventually_ge_atTop (Fintype.card κ : ℝ)),hcost (C+2)] with t h1 hκ hc
  have hp' : 0 < (m t : ℝ) := zero_lt_one.trans_le h1
  have hr : (⌊(m t : ℝ) ^ (9/10 : ℝ)⌋₊ : ℝ) ≤ (m t : ℝ) := by
    apply (Nat.floor_le (Real.rpow_nonneg hp'.le _)).trans
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le h1 (show (9/10 : ℝ) ≤ 1 by norm_num)
  apply lt_of_le_of_lt _ hc.2
  calc
    _ ≤ (m t : ℝ) * m t * ((m t : ℝ)^C / 2^(m t)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hκ hr (by positivity) hp'.le) (by positivity)
    _ = _ := by rw [pow_add]; ring

#print axioms sepAllScaleFinal
end Q484.Tensor
