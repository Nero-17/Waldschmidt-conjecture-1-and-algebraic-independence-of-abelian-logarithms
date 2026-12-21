import N28DiskColumns
import N28LongDisk

namespace Q484.N28

variable {K : Type*} [NormedField K] [CharZero K] [CompleteSpace K]

theorem commonLegendreDisk (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    {p : ℕ} [Fact p.Prime]
    (hnorm : ∀ m : ℕ, m ≠ 0 → ‖(m : K)‖ = ‖(p : K)‖ ^ multiplicity p m)
    {a : K} (h0 : a ≠ 0) (h1 : a ≠ 1) (e u r s t : K)
    (hint : ∀ i, ‖longCoeff u r s t a i‖ ≤ 1) (hunit : ‖longDisc u a‖ = 1) :
    ∃ (f df g dg : ℕ → K) (ρ : ℝ), LegendreTaylor a f df ∧ LegendreTaylor a g dg ∧
      f 0 = 1 ∧ g 0 = 0 ∧ df 0 = e ∧ dg 0 = 1 ∧ 0 < ρ ∧
      ∀ z : K, ‖z - a‖ < ρ →
        (∀ v ∈ [f, df, g, dg], Summable (fun n : ℕ => v n * (z - a) ^ n)) ∧
        (∀ i : Fin 5, ‖longCoeff u r s t z i‖ ≤ 1 ∧
          ‖longCoeff u r s t z i - longCoeff u r s t a i‖ < 1) ∧
        ‖longDisc u z‖ = 1 := by
  obtain ⟨f, df, g, dg, R, hf, hg, hf0, hg0, hdf, hdg, hR, hs⟩ :=
    diskColumns ultra hnorm h0 h1 e
  obtain ⟨S, hS, hl⟩ := longDisk ultra a u r s t hint hunit
  refine ⟨f, df, g, dg, min R S, hf, hg, hf0, hg0, hdf, hdg, lt_min hR hS, ?_⟩
  intro z hz
  exact ⟨hs z (hz.trans_le (min_le_left _ _)), hl z (hz.trans_le (min_le_right _ _))⟩

end Q484.N28
