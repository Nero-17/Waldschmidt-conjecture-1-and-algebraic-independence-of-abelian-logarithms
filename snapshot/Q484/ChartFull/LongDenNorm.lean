import Q484.Signed.CMPointDenNorm
import Q484.HeightDisk.LargeXNorm

namespace Q484.Signed
open Q484.Height Q484.HeightDisk

theorem long_den_norm {K : Type*} [NontriviallyNormedField K] [CharZero K]
    [IsUltrametricDist K] (W : WeierstrassCurve.Affine ℤ)
    (P : (W.map (Int.castRingHom ℚ)).Point) (hx : 1 < ‖(bernardiX P : K)‖) :
    ‖(Nat.sqrt (bernardiX P).den : K)‖ = ‖-(bernardiX P : K) / (bernardiY P : K)‖ := by
  have hd := cm_point_den_norm (K := K) W P
  rw [max_eq_right hx.le] at hd
  cases P with
  | zero =>
    change 1 < ‖((0 : ℚ) : K)‖ at hx
    norm_num at hx
  | some x y h =>
    simp only [bernardiX, bernardiY] at hx hd ⊢
    have he := ((W.map (Int.castRingHom ℚ)).equation_iff x y).mp h.1
    change y^2 + (W.a₁ : ℚ)*x*y + (W.a₃ : ℚ)*y =
      x^3 + (W.a₂ : ℚ)*x^2 + (W.a₄ : ℚ)*x + (W.a₆ : ℚ) at he
    have hc := congrArg (fun z : ℚ => (z : K)) he
    push_cast at hc
    have hy := largeXNorm (WeierstrassCurve.map W (Int.castRingHom K)) (x : K) (y : K)
      (IsUltrametricDist.norm_intCast_le_one K W.a₁)
      (IsUltrametricDist.norm_intCast_le_one K W.a₂)
      (IsUltrametricDist.norm_intCast_le_one K W.a₃)
      (IsUltrametricDist.norm_intCast_le_one K W.a₄)
      (IsUltrametricDist.norm_intCast_le_one K W.a₆) hc hx
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_div, norm_neg, div_pow, hy, eq_div_iff (pow_ne_zero 3 (zero_lt_one.trans hx).ne')]
    calc
      _ = ‖(x : K)‖^2 * (‖(x : K)‖ * ‖(Nat.sqrt x.den : K)‖^2) := by ring
      _ = _ := by rw [hd, mul_one]

#print axioms long_den_norm
end Q484.Signed
