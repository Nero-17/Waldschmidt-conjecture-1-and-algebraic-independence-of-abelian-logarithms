import Q484.Unnumbered.SampleSequence

namespace Q484.Unnumbered
open Real Filter

/-- The denominator and the coprime level are chosen before the exponent.
Only the quadratic coefficient needs a growth bound. -/
theorem u26_approx {p : ℕ} (hp : p.Prime) :
    ∃ (q : ℕ → ℚ) (m : ℕ → ℕ),
      Tendsto (fun n => (q n).den) atTop atTop ∧
      Tendsto (fun n => (m n : ℝ)) atTop atTop ∧
      (∀ n, (m n).Coprime p ∧ |4*π^2 - q n| < 1 / ((q n).den : ℝ)^2 ∧
        (2:ℝ) ^ √(log (q n).den / log 2) ≤ m n ∧
        (m n:ℝ) ≤ 2 ^ (1 + √(log (q n).den / log 2))) ∧
      ∀ D : ℕ, ∀ᶠ n in atTop, ∀ a b c : ℤ, |(a : ℝ)| ≤ (m n : ℝ)^D →
        ¬ (a = 0 ∧ b = 0 ∧ c = 0) →
        1 / (2*((q n).den : ℝ)) ≤
          ‖(a : ℂ)*(2*π*Complex.I)^2 + b*(2*π*Complex.I) + c‖ := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (approx_level hp)
  choose q hq he using fun n : ℕ => Tensor.sepPiApproximants (N+n)
  choose m hm hlo hhi using fun n => hN (q n).den (by have := hq n; omega)
  have hd : Tendsto (fun n => (q n).den) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ (q n).den by have := hq n; omega) tendsto_id
  have ht : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_atTop_mono hlo (approx_lower_tendsto.comp hd)
  have hr : Tendsto (fun n => ((q n).den : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd
  refine ⟨q,m,hd,ht,fun n => ⟨hm n,he n,hlo n,hhi n⟩,fun D => ?_⟩
  filter_upwards [hr.eventually (sep_log_upper D), ht.eventually (eventually_gt_atTop 0)]
    with n hu hpos
  intro a b c ha hn
  have hsmall : 2 * |(a : ℝ)| < ((q n).den : ℝ) :=
    (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)).trans_lt (hu _ hpos (hhi n))
  have hi : 2 * |a| < ((q n).den : ℤ) := by exact_mod_cast hsmall
  exact le_of_not_gt fun h => hn (Tensor.sepApproxComplex (q n) a b c (he n) hi h)

#print axioms u26_approx
end Q484.Unnumbered
