import JUNSevenOutputs
open Filter Topology
namespace Q484.AddGauss

theorem n7_normalized_limit_of_local_law {L V : Type*} [NontriviallyNormedField L]
    [NormedAddCommGroup V] [NormedSpace L V]
    (F : V → V → V) (P f : V → V) (x y : V)
    (q : L) (hq : q ≠ 0) (hsmall : ‖q‖ < 1)
    (C r : ℝ) (hC : 0 ≤ C) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (decay : ∀ z : V, ‖z‖ ≤ r → ∀ n : ℕ, ‖P^[n] z‖ ≤ ‖q‖ ^ n * ‖z‖)
    (law : ∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r → P (F u v) = F (P u) (P v))
    (quad : ∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r →
      ‖F u v - (u + v)‖ ≤ C * (max ‖u‖ ‖v‖) ^ 2)
    (lim : ∀ z ∈ ({x,y,F x y} : Set V), Tendsto
      (fun n : ℕ => (q ^ n)⁻¹ • P^[n] z) atTop (𝓝 (f z))) :
    f (F x y) = f x + f y := by
  have hr := (norm_nonneg x).trans hx
  have bound (z : V) (hz : ‖z‖ ≤ r) (n : ℕ) :
      ‖P^[n] z‖ ≤ ‖q‖ ^ n * r :=
    (decay z hz n).trans (mul_le_mul_of_nonneg_left hz (by positivity))
  have inside (z : V) (hz : ‖z‖ ≤ r) (n : ℕ) : ‖P^[n] z‖ ≤ r :=
    (bound z hz n).trans (mul_le_of_le_one_left hr
      (pow_le_one₀ (norm_nonneg q) hsmall.le))
  have compat (n : ℕ) : P^[n] (F x y) = F (P^[n] x) (P^[n] y) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply', ih]
      exact law _ _ (inside x hx n) (inside y hy n)
  refine n7_normalized_limit_law F P f x y q hq hsmall lim compat (C * r ^ 2) ?_
  exact Eventually.of_forall fun n => by
    refine (quad _ _ (inside x hx n) (inside y hy n)).trans ?_
    calc
      _ ≤ C * (‖q‖ ^ n * r) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _))
          (max_le (bound x hx n) (bound y hy n)) 2) hC
      _ = _ := by ring

end Q484.AddGauss
