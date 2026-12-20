import Mathlib
namespace Q484.JointCrystal
open Filter Topology

theorem entry75LocalMultiplier {C : Type*} [AddCommGroup C]
    (pp : PeriodPair) (exp : ℂ →+ C) (fc : AddMonoid.End C)
    (ker : ∀ z, exp z = 0 ↔ z ∈ pp.lattice)
    (lift : ∃ h : ℂ → ℂ, DifferentiableAt ℂ h 0 ∧ h 0 = 0 ∧
      ∀ᶠ z in 𝓝 0, exp (h z) = fc (exp z)) :
    ∃ t : ℂ, ∀ z, exp (t*z) = fc (exp z) := by
  obtain ⟨h, hd, h0, he⟩ := lift
  refine ⟨deriv h 0, fun z => ?_⟩
  by_cases hz : z = 0
  · simp [hz]
  have hn : ∀ᶠ n : ℕ in atTop, (n : ℂ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact_mod_cast hn.ne'
  have ht : Tendsto (fun n : ℕ => z / (n : ℂ)) atTop (𝓝 0) := by
    have ht' := (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [Function.comp_def, div_eq_mul_inv] using ht'.const_mul z
  have hp : Tendsto (fun n : ℕ => z / (n : ℂ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, hn.mono fun n hne => div_ne_zero hz hne⟩
  have lim : Tendsto (fun n : ℕ => n • h (z / (n : ℂ))) atTop (𝓝 (deriv h 0 * z)) := by
    apply (((hasDerivAt_iff_tendsto_slope_zero.mp hd.hasDerivAt).comp hp).mul_const z).congr'
    filter_upwards [hn] with n hne
    simp only [Function.comp_apply, zero_add, h0, sub_zero, smul_eq_mul, nsmul_eq_mul]
    field_simp
  have ev : ∀ᶠ n : ℕ in atTop, exp (n • h (z / (n : ℂ))) = fc (exp z) := by
    filter_upwards [hn, ht.eventually he] with n hne eq
    rw [map_nsmul, eq, ← map_nsmul, ← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hne]
  obtain ⟨m, hm⟩ := ev.exists
  let a := m • h (z / (m : ℂ))
  have hu := (lim.sub_const a).eventually
    (pp.compl_lattice_sdiff_singleton_mem_nhds (deriv h 0 * z - a))
  obtain ⟨n, hne, heq⟩ := (hu.and ev).exists
  have ha : exp a = fc (exp z) := hm
  have hv : n • h (z / (n : ℂ)) - a ∈ pp.lattice :=
    (ker _).mp (by rw [map_sub, heq, ha, sub_self])
  have he' : n • h (z / (n : ℂ)) - a = deriv h 0 * z - a := by
    by_contra hne'
    exact hne ⟨hv, hne'⟩
  rw [← sub_left_injective he', heq]

#print axioms entry75LocalMultiplier
end Q484.JointCrystal
