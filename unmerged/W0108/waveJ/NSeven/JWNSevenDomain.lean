import JVNSevenDomain
import JXNSevenRadius

open Filter Topology
namespace Q484.Main

theorem jwNSeven_limit_injective
    {L V : Type*} [NontriviallyNormedField L] [NormedAddCommGroup V]
    [NormedSpace L V] [IsUltrametricDist V] [CompleteSpace V]
    {f : V → V} {q : L} {C r : ℝ}
    (hC : 0 ≤ C) (hr : C * r < ‖q‖) (hq : ‖q‖ < 1) (h0 : f 0 = 0)
    (hf : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖(f x - q • x) - (f y - q • y)‖ ≤ C * max ‖x‖ ‖y‖ * ‖x - y‖) :
    ∃ g : V → V, (∀ x, ‖x‖ ≤ r →
      Tendsto (fun n : ℕ => (q ^ n)⁻¹ • f^[n] x) atTop (𝓝 (g x)) ∧
      g (f x) = q • g x) ∧
      (∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖g x - g y‖ = ‖x - y‖) ∧
      Set.InjOn g {x | ‖x‖ ≤ r} := by
  classical
  have hquad (z : V) (hz : ‖z‖ ≤ r) : ‖f z - q • z‖ ≤ C * ‖z‖ ^ 2 := by
    have hz0 : ‖(0 : V)‖ ≤ r := by rw [norm_zero]; exact (norm_nonneg z).trans hz
    simpa [h0, max_eq_left (norm_nonneg z), sq, mul_assoc] using hf z 0 hz hz0
  let g : V → V := fun x => if hx : ‖x‖ ≤ r then
    Classical.choose (jvNSeven_normalized_scale hC hr hq hquad hx) else 0
  have hg (x : V) (hx : ‖x‖ ≤ r) :
      Tendsto (fun n : ℕ => (q ^ n)⁻¹ • f^[n] x) atTop (𝓝 (g x)) ∧
      Tendsto (fun n : ℕ => (q ^ n)⁻¹ • f^[n] (f x)) atTop (𝓝 (q • g x)) := by
    simp only [g, dif_pos hx]
    exact Classical.choose_spec (jvNSeven_normalized_scale hC hr hq hquad hx)
  have hi (x y : V) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
      ‖g x - g y‖ = ‖x - y‖ := by
    have hp : 0 < ‖q‖ := lt_of_le_of_lt (mul_nonneg hC ((norm_nonneg x).trans hx)) hr
    refine tendsto_nhds_unique ((hg x hx).1.sub (hg y hy).1).norm ?_
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    change ‖x - y‖ = ‖(q ^ n)⁻¹ • f^[n] x - (q ^ n)⁻¹ • f^[n] y‖
    rw [← smul_sub, norm_smul, norm_inv, norm_pow,
      jxNSeven_iterate_scale hC hr hq h0 hf hx hy n, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero n hp.ne'), one_mul]
  refine ⟨g, ?_, hi, ?_⟩
  · intro x hx
    have hfx : ‖f x‖ ≤ r := by
      simpa using (jtNSeven_iterate_bound hC hr hq hquad hx 1).2
    exact ⟨(hg x hx).1, tendsto_nhds_unique (hg (f x) hfx).1 (hg x hx).2⟩
  · intro x hx y hy hxy
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [← hi x y hx hy, hxy, sub_self, norm_zero]

end Q484.Main
