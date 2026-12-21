import JMNSevenOutputs
open Filter Topology
namespace Q484.AddGauss

theorem n7_normalized_limit_add {G L V : Type*} [AddCommGroup G]
    [NontriviallyNormedField L] [NormedAddCommGroup V] [NormedSpace L V]
    (p : ℕ) (q : L) (hq : q ≠ 0) (hsmall : ‖q‖ < 1)
    (u f : G → V) (x y : G)
    (lim : ∀ z ∈ ({x,y,x+y} : Set G), Tendsto
      (fun n : ℕ => (q ^ n)⁻¹ • u (p ^ n • z)) atTop (𝓝 (f z)))
    (C : ℝ) (quad : ∀ᶠ n : ℕ in atTop,
      ‖u (p ^ n • x + p ^ n • y) - (u (p ^ n • x) + u (p ^ n • y))‖ ≤
        C * (‖q‖ ^ n) ^ 2) : f (x+y) = f x + f y := by
  have ht := (lim (x+y) (by simp)).sub ((lim x (by simp)).add (lim y (by simp)))
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique ht
  simpa only [smul_add, smul_sub] using n7_scaled_error q hq hsmall C
    (fun n => u (p ^ n • x + p ^ n • y) - (u (p ^ n • x) + u (p ^ n • y))) quad

theorem n7_normalized_limit_law {L V : Type*} [NontriviallyNormedField L]
    [NormedAddCommGroup V] [NormedSpace L V]
    (F : V → V → V) (P f : V → V) (x y : V)
    (q : L) (hq : q ≠ 0) (hsmall : ‖q‖ < 1)
    (lim : ∀ z ∈ ({x,y,F x y} : Set V), Tendsto
      (fun n : ℕ => (q ^ n)⁻¹ • P^[n] z) atTop (𝓝 (f z)))
    (compat : ∀ n : ℕ, P^[n] (F x y) = F (P^[n] x) (P^[n] y))
    (C : ℝ) (quad : ∀ᶠ n : ℕ in atTop,
      ‖F (P^[n] x) (P^[n] y) - (P^[n] x + P^[n] y)‖ ≤ C * (‖q‖ ^ n) ^ 2) :
    f (F x y) = f x + f y := by
  have ht := (lim (F x y) (by simp)).sub ((lim x (by simp)).add (lim y (by simp)))
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique ht
  simpa only [compat, smul_add, smul_sub] using n7_scaled_error q hq hsmall C
    (fun n => F (P^[n] x) (P^[n] y) - (P^[n] x + P^[n] y)) quad

end Q484.AddGauss
