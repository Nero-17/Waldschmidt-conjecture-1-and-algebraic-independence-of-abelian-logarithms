import Q484.Unnumbered.AppABridge
import Q484.Unnumbered.ApproxLevel
import Q484.Unnumbered.ApproxGrowth
namespace Q484.Unnumbered
open Real Filter

theorem sample_sequence {p : ℕ} (hp : p.Prime) :
    ∃ (q : ℕ → ℚ) (m : ℕ → ℕ), Tendsto (fun n => (m n : ℝ)) atTop atTop ∧
    (∀ n, (m n).Coprime p ∧ |4*π^2 - q n| < 1 / ((q n).den : ℝ)^2) ∧
    ∀ C : ℕ, ∀ᶠ n in atTop,
      2 * (m n : ℝ)^C < (q n).den ∧
      (m n : ℝ)^C / 2^(m n) < 1 / (2*((q n).den : ℝ)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (approx_level hp)
  choose q hq he using fun n : ℕ => Tensor.sepPiApproximants (N+n)
  choose m hm hlo hhi using fun n => hN (q n).den (by have := hq n; omega)
  have hd : Tendsto (fun n => (q n).den) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ (q n).den by have := hq n; omega) tendsto_id
  have ht : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_atTop_mono hlo (approx_lower_tendsto.comp hd)
  have hr : Tendsto (fun n => ((q n).den : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd
  refine ⟨q,m,ht,fun n => ⟨hm n,he n⟩,fun C => ?_⟩
  filter_upwards [hr.eventually (sep_log_upper C), ht.eventually (sep_log_lower C),
    hr.eventually (eventually_ge_atTop 1), ht.eventually (eventually_gt_atTop 0)] with n hu hl h1 h0
  refine ⟨hu _ h0 (hhi n), ?_⟩
  have h := hl _ h1 (hlo n)
  rw [Real.rpow_natCast] at h
  have hd0 : 0 < ((q n).den : ℝ) := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact h

#print axioms sample_sequence
end Q484.Unnumbered
