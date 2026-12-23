import JActualNative17HPDeriv
import JActualNative17HPFactor
namespace Q484.Native1421
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] [CharZero K]

def hpInner146 (g₂ : K) : ℕ → MvPolynomial (Fin 3) K
  | 0 => 0
  | 1 => -X 2
  | n+2 => ((Nat.factorial (n+2) : K)⁻¹) • (-hpXDeriv g₂ n)

theorem hpInner146_clear (g₂ : K) (n : ℕ) :
    (Nat.factorial (n+2) : K) • hpInner146 g₂ (n+2) = -hpXDeriv g₂ n := by
  have hn : (Nat.factorial (n+2) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hpInner146, smul_smul, mul_inv_cancel₀ hn, one_smul]

theorem hpInner146_rec (g₂ : K) (n : ℕ) :
    hpZ g₂ ((Nat.factorial (n+2) : K) • hpInner146 g₂ (n+2)) =
      (Nat.factorial (n+3) : K) • hpInner146 g₂ (n+3) := by
  rw [hpInner146_clear g₂ n, hpInner146_clear g₂ (n+1), map_neg]
  rfl

theorem hpInner146_initial (g₂ : K) :
    hpInner146 g₂ 0 = 0 ∧ hpInner146 g₂ 1 = -X 2 ∧
    hpZ g₂ (hpInner146 g₂ 1) = -X 0 ∧
    (2 : K) • hpInner146 g₂ 2 = -X 0 ∧
    (6 : K) • hpInner146 g₂ 3 = -X 1 ∧
    (24 : K) • hpInner146 g₂ 4 = -(6 * X 0 ^ 2 - C (g₂ / 2)) := by
  refine ⟨rfl,rfl,?_,?_,?_,?_⟩
  · rw [hpInner146,map_neg,hpZ_b]
  · have h := hpInner146_clear g₂ 0
    norm_num [Nat.factorial,hpXDeriv] at h
    exact h
  · have h := hpInner146_clear g₂ 1
    rw [show hpXDeriv g₂ 1 = X 1 by rw [hpXDeriv,hpXDeriv,hpZ_X]] at h
    norm_num [Nat.factorial] at h
    exact h
  · have h := hpInner146_clear g₂ 2
    rw [hpXDeriv_two] at h
    norm_num [Nat.factorial] at h
    simpa only [neg_sub] using h

theorem hpInner146_series (g₂ : K) (P Q : PowerSeries K)
    (hP : PowerSeries.constantCoeff P = 1) (hQ : PowerSeries.constantCoeff Q = 1) :
    PowerSeries.constantCoeff (P*Q)⁻¹ = 1 ∧
    ∀ n : ℕ, (Nat.factorial (n+2) : K) • hpInner146 g₂ (n+2) =
      -((hpZ g₂ : MvPolynomial (Fin 3) K → MvPolynomial (Fin 3) K)^[n] (X 0)) := by
  refine ⟨(hpSeries_factor P Q hP hQ).2.1,fun n => ?_⟩
  rw [hpInner146_clear,hpXDeriv_iter]
end
end Q484.Native1421
