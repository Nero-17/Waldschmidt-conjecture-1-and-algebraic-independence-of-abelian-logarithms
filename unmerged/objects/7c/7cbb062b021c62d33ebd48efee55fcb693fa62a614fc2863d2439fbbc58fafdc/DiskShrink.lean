import Mathlib
namespace Q484.HeightDisk
open Filter Topology
variable {I L : Type*} [Finite I] [NormedRing L] [Nontrivial L]

theorem diskShrink (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (x : I → L) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k : ℕ in atTop, (∀ i, ‖(p^k : ℕ) • x i‖ ≤ min r ((p:ℝ)^6)⁻¹) ∧
      ∀ N : ℕ, ¬ p ∣ N → Nat.Coprime (p^k) N ∧ IsUnit (((p^k : ℕ) : ZMod N)) := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have he : ∀ᶠ k : ℕ in atTop, ∀ i, ‖(p^k : ℕ) • x i‖ ≤ min r ((p:ℝ)^6)⁻¹ := by
    apply eventually_all.mpr
    intro i
    have ht : Tendsto (fun k : ℕ => ((p:ℚ_[p])^k) • x i) atTop (𝓝 0) := by
      simpa only [zero_smul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (Padic.norm_p_lt_one (p := p))).smul_const (x i)
    have h := ht.norm.eventually (gt_mem_nhds
      (show ‖(0:L)‖ < min r ((p:ℝ)^6)⁻¹ by rw [norm_zero]; positivity))
    filter_upwards [h] with k hk
    simpa only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] using hk.le
  filter_upwards [he] with k hk
  refine ⟨hk,fun N hN => ?_⟩
  have hc := (hp.out.coprime_iff_not_dvd.mpr hN).pow_left k
  exact ⟨hc,(ZMod.isUnit_iff_coprime _ _).mpr hc⟩
#print axioms diskShrink
end Q484.HeightDisk
