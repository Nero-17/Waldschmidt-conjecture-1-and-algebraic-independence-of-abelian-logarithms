import Q484.Unnumbered.AllScaleBounds
import Q484.Unnumbered.AppAFull

namespace Q484.Tensor
open Filter Asymptotics Real

/-- One sequence works for every fixed polynomial grid and error exponent.
The witness may depend on the scale, subgroup, frame and node. -/
theorem sepAllScaleFull {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ → ℕ, Tendsto (fun t => (m t : ℝ)) atTop atTop ∧
      (∀ t, (m t).Coprime p) ∧
      ∀ (κ ι : Type) [Fintype κ] [DecidableEq κ] (C D : ℕ)
        (grid : ℕ → Finset ℤ) (passes : ℕ → ℤ → ι → Prop)
        [∀ t, DecidablePred (fun z => ∃ i, passes t z i)],
        (∀ᶠ t in atTop, ∀ z ∈ grid t, |(z : ℝ)| ≤ (m t : ℝ)^D) →
        (∀ᶠ t in atTop, ∀ z ∈ grid t, z ≠ 0 → z ≠ 1 →
          z ≠ -((2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊) →
          ∀ i, passes t z i → Nonempty (SepFull κ (m t) z
            ((2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1)
            ((m t : ℝ)^C / 2^(m t)))) →
        (fun t => ((grid t).filter fun z => ∃ i, passes t z i).card : ℕ → ℝ)
          =o[atTop] (fun t => (m t : ℝ)) := by
  obtain ⟨q,m,hm,hq,hcost,hproj⟩ := sepAllScaleFinal hp
  refine ⟨m,hm,fun t => (hq t).1,?_⟩
  intro κ ι _ _ C D grid passes _ hgrid hgeo
  apply hproj κ ι C grid passes
  filter_upwards [hm.eventually (eventually_ge_atTop 2),
    hm.eventually (eventually_ge_atTop ((Fintype.card κ : ℝ)+1)),
    hm.eventually (eventually_ge_atTop (Nat.factorial 9 : ℝ)),
    hcost (D+2+(D+2)+2),hcost (C+3),hgrid,hgeo] with t ha hb hc hd he hg hh
  intro z hz hz0 hz1 hz2 i hi
  obtain ⟨w⟩ := hh z hz hz0 hz1 hz2 i hi
  obtain ⟨hδ,hu⟩ := sepFullBounds (z := z) D C (q t) (Fintype.card κ)
    ha hb hc (hg z hz) hd.1 he.2
  refine w.project (q t) (hq t).2 (by positivity) hδ ?_ hz1 ?_
  · simpa only [Int.cast_abs] using hu
  · intro h
    apply hz2
    rw [h]
    ring


#print axioms sepAllScaleFull
end Q484.Tensor

