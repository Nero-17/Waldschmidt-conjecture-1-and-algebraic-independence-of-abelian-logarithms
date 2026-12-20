import Q484.HeightFull.DivisionIntegralSlope

namespace Q484.Height
open Polynomial
noncomputable section
variable {K : Type} [Field K] [CharZero K]

/-- The fibre here lies over one fixed target. The coordinates are the
translated abscissa, doubled ordinate and affine vector coordinate. -/
theorem division_integral_simultaneous {Q T : Type} [Fintype T]
    (d N : ℕ) (x₀ b₀ b₂ b₄ b₆ : K) (Φ Ψ : K[X])
    (x Y b : Q → K) (t : T → K) (translate : Q → T → Q) (m : Q → T → K)
    (hx₀ : IsIntegral ℤ ((d:K)*x₀)) (hb₀ : IsIntegral ℤ ((d:K)*b₀))
    (h₂ : IsIntegral ℤ b₂) (h₄ : IsIntegral ℤ b₄) (h₆ : IsIntegral ℤ b₆)
    (hΦ : ∀ i, IsIntegral ℤ (Φ.coeff i)) (hΨ : ∀ i, IsIntegral ℤ (Ψ.coeff i))
    (monic : (Φ-C x₀*Ψ).Monic) (lead : Ψ.leadingCoeff = (N:K)^2)
    (root : ∀ a, Φ.eval (x a) = x₀ * Ψ.eval (x a)) (torsion : ∀ i, Ψ.eval (t i) = 0)
    (curve : ∀ a, Y a^2 = 4*x a^3+b₂*x a^2+2*b₄*x a+b₆)
    (slope : ∀ a i, m a i^2 = (x a+b₂/12)+(t i+b₂/12)+(x (translate a i)+b₂/12))
    (sum : ∀ a, ∑ i, m a i = (N:K)^2*b a-N*b₀) :
    let D : ℕ := 12*d^2*N^3
    ∀ a, IsIntegral ℤ ((D:K)*(x a+b₂/12)) ∧
      IsIntegral ℤ ((D:K)*Y a) ∧ IsIntegral ℤ ((D:K)*b a) := by
  intro D a
  have hd : IsIntegral ℤ (d:K) := isIntegral_natCast d
  have hn : IsIntegral ℤ (N:K) := isIntegral_natCast N
  have c : IsIntegral ℤ (12:K) := by simpa using (isIntegral_natCast (R := ℤ) (B := K) 12)
  have hx (u : Q) := division_phi_integral Φ Ψ x₀ (x u) d hx₀ hΦ hΨ monic (root u)
  have ht (i : T) : IsIntegral ℤ ((N:K)^2*t i) := by
    rw [← lead]
    exact integral_leading_root Ψ _ hΨ (torsion i)
  have hm (i : T) := division_slope_integral d N _ _ _ _ _ (hx a) (ht i)
    (hx (translate a i)) h₂ (slope a i)
  have hY := division_ord_integral d _ _ _ _ _ (hx a) h₂ h₄ h₆ (curve a)
  have hb := division_b_integral d N _ _ _ hb₀ hm (sum a)
  have cast : (D:K) = 12*(d:K)^2*N^3 := by simp [D]
  rw [cast]
  refine ⟨?_,?_,?_⟩
  · convert ((hd.mul (hn.pow 3)).mul ((c.mul (hx a)).add (hd.mul h₂))) using 1
    ring
  · convert (c.mul (hn.pow 3)).mul hY using 1
    ring
  · convert hd.mul hb using 1
    ring

end
end Q484.Height

