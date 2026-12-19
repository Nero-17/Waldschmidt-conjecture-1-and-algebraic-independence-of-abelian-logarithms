import Q484.SignedOrders.DualClosed

namespace Q484.Signed
open scoped PowerSeries.WithPiTopology Topology
local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

theorem signedContinuousEval {p : ℕ} [Fact p.Prime] (n : ℕ) :
    Continuous (kummerEval p n) := by
  rw [continuous_iff_continuousAt]
  intro a
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (continuousAt_const (y := kummerEval p n a)).congr ?_
  filter_upwards [Metric.ball_mem_nhds a (zpow_pos hp (-(n : ℤ)))] with b hb
  have he := (Metric.mem_ball.mp hb).le
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, sub_eq_zero] at he
  exact congrArg (kummerCircle p n) he.symm

theorem signedTestsOfContinuous {J H : Type*} [AddCommGroup J] [TopologicalSpace J]
    [AddCommGroup H] {p : ℕ} [Fact p.Prime] [Module (PowerSeries ℤ_[p]) J]
    (tate : J →+ KummerChar H)
    (col : Fin 2 → J →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (reverseTate : ∀ χ : KummerChar J, Continuous χ → ∃ y : H, ∀ j, tate j y = χ j)
    (continuousCol : ∀ i, Continuous (col i)) :
    ∀ i k n, ∃ y : H, ∀ j, tate j y =
      kummerEval p n (PowerSeries.coeff k (col i j)) := by
  intro i k n
  exact reverseTate ((kummerEval p n).comp
    ((PowerSeries.coeff k).toAddMonoidHom.comp (col i).toAddMonoidHom))
    ((signedContinuousEval n).comp
      ((PowerSeries.WithPiTopology.continuous_coeff ℤ_[p] k).comp (continuousCol i)))

#print axioms signedTestsOfContinuous
end Q484.Signed
