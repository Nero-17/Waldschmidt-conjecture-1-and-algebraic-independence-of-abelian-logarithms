import Q484.HeightFull.DivisionDistributionSum
import Q484.HeightFull.DivisionDistributionDomain

namespace Q484.Height
open Polynomial
noncomputable section

theorem division_integral_from_periods {K G Q T : Type} [Field K] [CharZero K]
    [Algebra K ℂ] [AddCommGroup G] [Fintype T]
    {S : ℂ → ℂ} {Λ η : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ η)
    (u : ℂ →+ G) (exactness : ∀ w, u w = 0 ↔ ∃ a, Λ a = w)
    (zeroes : ∀ w, S w = 0 ↔ u w = 0) (inj : Function.Injective Λ)
    (span : ∀ w : ℂ, ∃ a b : ℝ, w = a * Λ (1,0) + b * Λ (0,1))
    (odd : ∀ w, S (-w) = -S w)
    (d N : ℕ) (hN : 0 < N) (card : Fintype.card T + 1 = N^2)
    (v : T → ℂ) (torsion : ∀ i, N • u (v i) = 0)
    (cover : ∀ g : G, N • g = 0 → ∃! i : Option T, u (i.elim 0 v) = g)
    (ζ : ℂ → ℂ) (ds : ∀ w, S w ≠ 0 → HasDerivAt S (ζ w*S w) w)
    (z τ : Q → ℂ) (hz : ∀ a, S (N*z a) ≠ 0)
    (x₀ b₀ b₂ b₄ b₆ : K) (Φ Ψ : K[X])
    (x Y b : Q → K) (t : T → K) (translate : Q → T → Q) (m : Q → T → K)
    (hx₀ : IsIntegral ℤ ((d:K)*x₀)) (hb₀ : IsIntegral ℤ ((d:K)*b₀))
    (h₂ : IsIntegral ℤ b₂) (h₄ : IsIntegral ℤ b₄) (h₆ : IsIntegral ℤ b₆)
    (hΦ : ∀ i, IsIntegral ℤ (Φ.coeff i)) (hΨ : ∀ i, IsIntegral ℤ (Ψ.coeff i))
    (monic : (Φ-C x₀*Ψ).Monic) (lead : Ψ.leadingCoeff = (N:K)^2)
    (root : ∀ a, Φ.eval (x a) = x₀ * Ψ.eval (x a)) (roots : ∀ i, Ψ.eval (t i) = 0)
    (curve : ∀ a, Y a^2 = 4*x a^3+b₂*x a^2+2*b₄*x a+b₆)
    (slope : ∀ a i, m a i^2 = (x a+b₂/12)+(t i+b₂/12)+(x (translate a i)+b₂/12))
    (add : ∀ a i, ζ (z a+v i) = ζ (z a) + ζ (v i) + algebraMap K ℂ (m a i))
    (base : ∀ a, algebraMap K ℂ (b a) = τ a-ζ (z a))
    (target : ∀ a, algebraMap K ℂ b₀ = N*τ a-ζ (N*z a)) :
    let D : ℕ := 12*d^2*N^3
    ∀ a, IsIntegral ℤ ((D:K)*(x a+b₂/12)) ∧
      IsIntegral ℤ ((D:K)*Y a) ∧ IsIntegral ℤ ((D:K)*b a) := by
  refine division_integral_simultaneous d N x₀ b₀ b₂ b₄ b₆ Φ Ψ x Y b t translate m
    hx₀ hb₀ h₂ h₄ h₆ hΦ hΨ monic lead root roots curve slope ?_
  intro a
  exact h.division_sum_liouville u exactness zeroes inj odd N hN card v
    (compact_period_domain Λ span) torsion cover ζ ds (z a) (τ a) (hz a)
    (m a) (b a) b₀ (add a) (base a) (target a)

end
end Q484.Height
