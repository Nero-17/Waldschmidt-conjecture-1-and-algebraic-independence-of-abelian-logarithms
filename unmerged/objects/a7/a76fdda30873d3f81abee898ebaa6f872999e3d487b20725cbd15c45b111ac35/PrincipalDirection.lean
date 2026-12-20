import Q484.HeightComplex.ChartDeriv

namespace Q484.Height
variable {z t γ X Y ζ S : ℂ → ℂ} {w dz dt dg g₂ q : ℂ}

theorem principalXYZ (hz : HasDerivAt z dz w) (ht : HasDerivAt t dt w)
    (hX : HasDerivAt X (Y (z w)) (z w))
    (hY : HasDerivAt Y (6 * X (z w)^2 - g₂/2) (z w))
    (hζ : HasDerivAt ζ (-X (z w)) (z w)) :
    HasDerivAt (fun u => X (z u)) (Y (z w) * dz) w ∧
    HasDerivAt (fun u => Y (z u)) ((6 * X (z w)^2 - g₂/2) * dz) w ∧
    HasDerivAt (fun u => t u - ζ (z u)) (dt + X (z w) * dz) w := by
  refine ⟨hX.comp w hz, hY.comp w hz, ?_⟩
  rw [← sub_neg_eq_add, ← neg_mul]
  exact ht.sub (hζ.comp w hz)

theorem principalInv (hz : HasDerivAt z dz w) (hX : HasDerivAt X (Y (z w)) (z w))
    (hne : X (z w) - X q ≠ 0) :
    HasDerivAt (fun u => (X (z u) - X q)⁻¹)
      (-Y (z w) * dz * ((X (z w) - X q)⁻¹)^2) w := by
  convert (((hX.comp w hz).sub_const (X q)).inv hne) using 1
  · rfl
  · simp only [Function.comp_apply, div_eq_mul_inv, inv_pow, neg_mul]

theorem principalLogFactor {a b c : ℂ}
    (h : a - b = c + (Y (z w) - Y q) / (2 * (X (z w) - X q))) :
    dg + dz * (a - b) - dt * q =
      (dg + c * dz - q * dt) + (Y (z w) - Y q)/2 * (X (z w) - X q)⁻¹ * dz := by
  rw [h, div_eq_mul_inv, mul_inv_rev]
  ring

theorem principalNode {s : ℂ}
    (hz : HasDerivAt z dz w) (ht : HasDerivAt t dt w) (hg : HasDerivAt γ dg w)
    (hX : HasDerivAt X (Y (z w)) (z w))
    (hY : HasDerivAt Y (6 * X (z w)^2 - g₂/2) (z w))
    (hζ : HasDerivAt ζ (-X (z w)) (z w)) (hne : X (z w) - X q ≠ 0)
    (hd : Differentiable ℂ S) (hs : s ≠ 0) (hq : S q ≠ 0)
    (h₀ : S (z w) ≠ 0) (h₁ : S (z w + q) ≠ 0)
    (hlog : ∀ u, S u ≠ 0 → deriv S u / S u = ζ u)
    (hadd : ζ (z w + q) - ζ (z w) =
      ζ q + (Y (z w) - Y q) / (2 * (X (z w) - X q))) :
    let y := fun a => Complex.exp (γ a) *
      (s * S (z a + q) / (S (z a) * S q) * Complex.exp (-(t a * q)))
    let d := (dg + ζ q * dz - q * dt) + (Y (z w) - Y q)/2 * (X (z w) - X q)⁻¹ * dz
    HasDerivAt (fun u => X (z u)) (Y (z w) * dz) w ∧
    HasDerivAt (fun u => Y (z u)) ((6 * X (z w)^2 - g₂/2) * dz) w ∧
    HasDerivAt (fun u => t u - ζ (z u)) (dt + X (z w) * dz) w ∧
    HasDerivAt (fun u => (X (z u) - X q)⁻¹)
      (-Y (z w) * dz * ((X (z w) - X q)⁻¹)^2) w ∧
    HasDerivAt y (y w * d) w ∧ HasDerivAt (fun a => (y a)⁻¹) (-(y w)⁻¹ * d) w := by
  intro y d
  obtain ⟨h₁x,h₁y,h₁b⟩ := principalXYZ hz ht hX hY hζ
  refine ⟨h₁x,h₁y,h₁b,principalInv hz hX hne,?_⟩
  have hy := Q484.HeightComplex.chart_torus_deriv hd hz ht hg hs hq h₀ h₁
  dsimp only at hy
  rw [hlog _ h₁, hlog _ h₀, principalLogFactor (dg := dg) (dz := dz) (dt := dt) hadd] at hy
  simpa only [y, d, mul_div_assoc] using hy

end Q484.Height
