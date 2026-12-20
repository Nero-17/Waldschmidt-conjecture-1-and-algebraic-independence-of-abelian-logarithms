import Q484.Crystal.TracePeriodPair
namespace Q484.JointCrystal
open Filter Topology
open scoped PeriodPair

theorem entry75WpInverse (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice)
    (hn : ℘'[L] z ≠ 0) :
    ∃ g : ℂ → ℂ, g (℘[L] z) = z ∧ DifferentiableAt ℂ g (℘[L] z) ∧
      ∀ᶠ x in 𝓝 (℘[L] z), ℘[L] (g x) = x := by
  have hd := (L.analyticOnNhd_weierstrassP z hz).hasStrictDerivAt
  rw [L.deriv_weierstrassP] at hd
  let i : ℂ ≃L[ℂ] ℂ :=
    { toFun := fun x => x * ℘'[L] z
      invFun := fun x => x / ℘'[L] z
      map_add' := fun x y => add_mul x y _
      map_smul' := fun x y => mul_assoc x y _
      left_inv := fun x => mul_div_cancel_right₀ x hn
      right_inv := fun x => div_mul_cancel₀ x hn
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h : HasStrictFDerivAt ℘[L] (i : ℂ →L[ℂ] ℂ) z := hd.hasStrictFDerivAt
  exact ⟨h.localInverse ℘[L] i z, h.localInverse_apply_image,
    h.to_localInverse.hasFDerivAt.differentiableAt, h.eventually_right_inverse⟩
#print axioms entry75WpInverse
end Q484.JointCrystal
