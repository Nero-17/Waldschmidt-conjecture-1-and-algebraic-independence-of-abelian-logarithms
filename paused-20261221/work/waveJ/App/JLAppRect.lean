import Q484.Appendix25.ScalePass

namespace Q484.Unnumbered20
open Q484.Tensor Q484.Stopping Filter Asymptotics Real
open scoped Classical

/-- The two active entries of the rectangular functional, on the very
levels used for all polynomial grids. The parameter u is the coefficient
of Z(1) subtracted from Z(z). -/
theorem rectangularFunctionalOnCommonLevels {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ → ℕ, Tendsto (fun t => (m t : ℝ)) atTop atTop ∧
      (∀ t, (m t).Coprime p) ∧
      (∀ t, let H := (2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1;
            Function.Surjective (fun x : ZMod (m t) × ZMod (m t) =>
              x.1 - (H : ZMod (m t)) * x.2) ∧
            (∀ x : ℤ × ℤ, x.1 - H * x.2 = 0 ↔ ∃ a : ℤ, x = (H * a, a)) ∧
            ∀ z : ℤ, let u := ((z : ℚ)^2 + (H : ℚ) * z) / (1 + (H : ℚ));
                     (z : ℚ)^2 - u - (H : ℚ) * (-(z : ℚ) + u) = 0) ∧
      (∀ᶠ t in atTop, ∀ (N : ℕ) [NeZero (m t)] [NeZero N] (hd : m t ∣ N),
        let H := (2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1;
        let S := rectSubgroup hd H;
        S.index = m t ∧
        (S ⊔ (rectLattice H).map (rectReduce N)).index = m t ∧
        (∀ x, x ∈ rectLattice H ↔
          ∃! c : Fin 5 → ℤ, ∀ k, x k = ∑ j, c j * rectFive H j k) ∧
        ((2:ℝ) ^ Real.sqrt (log (m t) / log 2)) ^ ((1:ℝ)/4) *
          (∏ j, ‖fun k => (rectFive H j k : ℝ)‖) ≤ (m t : ℝ)) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (d : ℕ) (grid : ℕ → Finset ℤ),
        (∀ᶠ t in atTop, ∀ z ∈ grid t, |(z : ℝ)| ≤ (m t : ℝ)^d) →
        (fun t => ((grid t).filter (appASamplePass κ (m t))).card : ℕ → ℝ)
          =o[atTop] (fun t => (m t : ℝ)) := by
  obtain ⟨m, hm, hcop, _, hall⟩ := appA_sample_join hp
  refine ⟨m, hm, hcop, ?_, ?_, hall⟩
  · intro t
    let H := (2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1
    refine ⟨fun y => ⟨(y, 0), by simp⟩, ?_, ?_⟩
    · rintro ⟨v, w⟩
      constructor
      · intro h
        exact ⟨w, Prod.ext (sub_eq_zero.mp h) rfl⟩
      · rintro ⟨a, ha⟩
        cases ha
        simp
    · intro z
      have h : 1 + (H : ℚ) ≠ 0 := by
        dsimp [H]
        push_cast
        rw [add_comm, sub_add_cancel]
        positivity
      change (z : ℚ)^2 - (((z : ℚ)^2 + (H : ℚ) * z) / (1 + (H : ℚ))) -
        (H : ℚ) * (-(z : ℚ) + (((z : ℚ)^2 + (H : ℚ) * z) / (1 + (H : ℚ)))) = 0
      field_simp
      <;> ring
  · have hl := Real.tendsto_log_atTop.comp hm
    filter_upwards [hl.eventually (eventually_ge_atTop (400 * log 2))] with t ht
    intro N _ _ hd H S
    have hlog : 400 ≤ log (m t) / log 2 :=
      (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr ht
    obtain ⟨hbasis, _, hi, hj, _, _, hcost⟩ :=
      rectLatticeBudget hd hlog (shift := 0) (by norm_num)
    refine ⟨hi, hj, hbasis, ?_⟩
    rw [hj, add_zero] at hcost
    exact hcost

#print axioms rectangularFunctionalOnCommonLevels
end Q484.Unnumbered20
