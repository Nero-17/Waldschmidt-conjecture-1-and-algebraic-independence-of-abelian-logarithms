import Q484.SingleCrystal.ChainWindowChart
namespace Q484.HeightFull
open Q484.Height.MarkedProjection Filter Topology
variable {I : Type} {J : I → Type} (D : EllipticChart J)
theorem psiChart_g₂_of_cubic (a b : ℂ)
    (h : ∀ z, D.S z ≠ 0 → D.Y z ^ 2 = 4 * D.X z ^ 3 - a * D.X z - b)
    {z : ℂ} (hz : D.S z ≠ 0) (hy : D.Y z ≠ 0) :
    a = D.g₂ := by
  have near : (fun t => D.Y t ^ 2) =ᶠ[𝓝 z] (fun t => 4 * D.X t ^ 3 - a * D.X t - b) := by
    filter_upwards [D.hd.continuous.continuousAt.eventually_ne hz] with t ht using h t ht
  have hx := D.hX z hz
  have left := (D.hY z hz).pow 2
  have right := (((hx.pow 3).const_mul (4:ℂ)).sub (hx.const_mul a)).sub_const b
  have he := left.unique (right.congr_of_eventuallyEq near)
  norm_num at he
  apply mul_right_cancel₀ hy
  linear_combination he
#print axioms psiChart_g₂_of_cubic
end Q484.HeightFull
