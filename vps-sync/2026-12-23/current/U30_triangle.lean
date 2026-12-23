import U30_extract
import U30_alphabet
import JATGAppLayerLimit
namespace Q484.Perimeter.Digits1513
open Q484.Tensor Real
open scoped Classical
theorem u30_triangle {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
    {Δ : Set (ℝ × ℝ) → ℝ} (G : Scalar.WholePlane 𝕜 Δ) (diag : G.diagonals)
    {a b x : ℝ × ℝ} (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hp : 0 < Δ {a,b,x}) :
    2 * Δ {a,b,x} ≤ Δ {a,b} + Δ {a,x} + Δ {b,x} := by
  by_contra! hg
  let ε := (2 * Δ {a,b,x} - (Δ {a,b} + Δ {a,x} + Δ {b,x})) / (2 * Δ {a,b,x})
  have he : 0 < ε := div_pos (sub_pos.mpr hg) (by positivity)
  have heq : ε * (2 * Δ {a,b,x}) =
      2 * Δ {a,b,x} - (Δ {a,b} + Δ {a,x} + Δ {b,x}) :=
    div_mul_cancel₀ _ (by positivity)
  obtain ⟨d,hd,hd'⟩ := layerExponent ε he
  have hd0 : 0 < d := by omega
  obtain ⟨F,_,hs,_,matching⟩ := u30_extract d
  have hm : 0 < F.card := by
    by_contra! hn
    rw [show F.card = 0 by omega,mul_zero] at hs
    exact (not_lt_of_ge hs) (pow_pos hd0 d)
  have hp' := Scalar.triangle_compare G diag hab hax hbx hp
    (4*(2*d)^d) (2*(2*d)^d*F.card) (by positivity) (by positivity) matching
  have hbound := (mul_le_mul_of_nonneg_right (hd' d le_rfl F.card hm hs).2 hp.le).trans hp'
  have hN : 1 < 4*(2*d)^d := by
    have : 0 < (2*d)^d := by positivity
    omega
  have hl := Real.log_pos (by exact_mod_cast hN : (1:ℝ) < ↑(4*(2*d)^d : ℕ))
  have hs' : Δ {a,b} + Δ {a,x} + Δ {b,x} < (2-ε)*Δ {a,b,x} := by
    linarith only [heq,hg]
  linarith only [hbound, mul_lt_mul_of_pos_left hs' hl]

end Q484.Perimeter.Digits1513
