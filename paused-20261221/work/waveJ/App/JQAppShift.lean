import Q484.Unnumbered.AppASampleJoinN6

namespace Q484.Tensor
open Filter Real Asymptotics
open scoped Classical

theorem appA_fixed_shift :
    2 * (1 / (100 * (3 : ℝ)^2 * 2)) * 2 * 5 = 1/90 ∧
    (1 : ℝ)/90 ≤ 1/50 := by norm_num

-- Coverage: paper lines 260, 289–292, 4958–4999. The five-vector
-- budget and the exceptional count use the same sequence from appA_sample_join.
theorem appA_actual_shift_join {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ → ℕ, Tendsto (fun t => (m t : ℝ)) atTop atTop ∧
      (∀ t, (m t).Coprime p) ∧
      (∀ d : ℕ,
        ∀ᶠ t in atTop, ∀ (N : ℕ) [NeZero (m t)] [NeZero N] (hm : m t ∣ N),
          N ≤ (m t)^d →
          let H := (2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1
          let S := rectSubgroup hm H
          ((2 : ℝ) ^ Real.sqrt (log (m t) / log 2)) ^ ((1 : ℝ)/4 + 1/90) *
            (∏ j, ‖fun k => (rectFive H j k : ℝ)‖) ≤
            ((S ⊔ (rectLattice H).map (rectReduce N)).index : ℝ)) ∧
      (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (D : ℕ) (grid : ℕ → Finset ℤ),
        (∀ᶠ t in atTop, ∀ z ∈ grid t, |(z : ℝ)| ≤ (m t : ℝ)^D) →
        (fun t => ((grid t).filter (appASamplePass κ (m t))).card : ℕ → ℝ)
          =o[atTop] (fun t => (m t : ℝ))) := by
  obtain ⟨m, hm, hc, hrect, hcount⟩ := appA_sample_join hp
  refine ⟨m, hm, hc, ?_, hcount⟩
  intro d
  obtain ⟨_, _, hb⟩ := hrect Complex.I (by simp) d
  filter_upwards [hb] with t ht
  intro N _ _ hd hN H S
  exact (ht N hd hN).2.2.2.2.2.2.1 (1/90) appA_fixed_shift.2

#print axioms appA_actual_shift_join
end Q484.Tensor
