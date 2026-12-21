import N28FactorialInv
import N28Convergence

namespace Q484.N28

variable {K : Type*} [NormedField K] [CharZero K] [CompleteSpace K]

theorem diskColumns (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    {p : ℕ} [Fact p.Prime]
    (hnorm : ∀ m : ℕ, m ≠ 0 → ‖(m : K)‖ = ‖(p : K)‖ ^ multiplicity p m)
    {a : K} (h0 : a ≠ 0) (h1 : a ≠ 1) (e : K) :
    ∃ (f df g dg : ℕ → K) (r : ℝ), LegendreTaylor a f df ∧ LegendreTaylor a g dg ∧
      f 0 = 1 ∧ g 0 = 0 ∧ df 0 = e ∧ dg 0 = 1 ∧ 0 < r ∧
      ∀ t : K, ‖t - a‖ < r → ∀ u ∈ [f, df, g, dg],
        Summable (fun n : ℕ => u n * (t - a) ^ n) := by
  obtain ⟨f, df, g, dg, B, hf, hg, hf0, hg0, hdf, hdg, hB, hb⟩ :=
    ordinaryColumns ultra hnorm h0 h1 e
  obtain ⟨r, hr, hs⟩ := commonSeriesDisk [f, df, g, dg] (zero_lt_one.trans_le hB) hb
  exact ⟨f, df, g, dg, r, hf, hg, hf0, hg0, hdf, hdg, hr, fun t => hs (t - a)⟩

end Q484.N28
