import JPNSevenRadius
open Filter Topology
namespace Q484.AddGauss
theorem n7_coord_quad_uniform
    {L : Type} [NontriviallyNormedField L] {d : ℕ}
    (f : (Fin d → L) → (Fin d → L)) (B : Fin d → ℝ)
    (h : ∀ i, ∀ᶠ z in 𝓝 (0 : Fin d → L),
      ‖f z i - z i‖ ≤ B i * ‖z‖ ^ 2) :
    ∀ᶠ z in 𝓝 (0 : Fin d → L),
      ‖f z - z‖ ≤ (∑ i, |B i|) * ‖z‖ ^ 2 := by
  filter_upwards [eventually_all.mpr h] with z hz
  apply (pi_norm_le_iff_of_nonneg (by positivity :
    0 ≤ (∑ i, |B i|) * ‖z‖ ^ 2)).mpr
  intro i
  have hi : B i ≤ ∑ j, |B j| :=
    (le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |B j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  exact (hz i).trans (mul_le_mul_of_nonneg_right hi (sq_nonneg _))
theorem n7_scaled_limit_deriv {L V : Type*} [NontriviallyNormedField L]
    [NormedAddCommGroup V] [NormedSpace L V]
    (q : L) (u : ℕ → V → V) (f : V → V) (C : ℝ)
    (lim : ∀ᶠ z in 𝓝 (0 : V), Tendsto (fun n : ℕ => (q ^ n)⁻¹ • u n z) atTop (𝓝 (f z)))
    (bound : ∀ᶠ z in 𝓝 (0 : V), ∀ᶠ n : ℕ in atTop,
      ‖(q ^ n)⁻¹ • u n z - z‖ ≤ C * ‖z‖ ^ 2) :
    HasFDerivAt f (ContinuousLinearMap.id L V) 0 := by
  apply n7_quad_identity_deriv f C
  filter_upwards [lim,bound] with z hz hb
  exact le_of_tendsto (hz.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => z) atTop (𝓝 z))).norm hb
end Q484.AddGauss
