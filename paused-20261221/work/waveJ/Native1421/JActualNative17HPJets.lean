import JActualNative17HPDeriv
namespace Q484.Native1421
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] [CharZero K]

def hpExponentCoeff (g₂ : K) : ℕ → MvPolynomial (Fin 3) K
  | 0 => 0
  | 1 => -X 2
  | n+2 => C ((Nat.factorial (n+2) : K)⁻¹) * (-hpXDeriv g₂ n)

theorem hpExponentCoeff_start (g₂ : K) :
    hpExponentCoeff g₂ 0 = 0 ∧ hpExponentCoeff g₂ 1 = -X 2 ∧
    hpExponentCoeff g₂ 2 = C ((2 : K)⁻¹) * (-X 0) ∧
    hpExponentCoeff g₂ 3 = C ((6 : K)⁻¹) * (-X 1) := by
  norm_num [hpExponentCoeff,hpXDeriv,hpZ_X,Nat.factorial]

theorem hpExponentCoeff_clear (g₂ : K) (n : ℕ) :
    C (Nat.factorial (n+2) : K) * hpExponentCoeff g₂ (n+2) = -hpXDeriv g₂ n := by
  have hn : (Nat.factorial (n+2) : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n+2)).ne'
  rw [hpExponentCoeff,← mul_assoc,← map_mul,mul_inv_cancel₀ hn,map_one,one_mul]

theorem hpExponentCoeff_step (g₂ : K) (n : ℕ) :
    hpZ g₂ (C (Nat.factorial (n+2) : K) * hpExponentCoeff g₂ (n+2)) =
      C (Nat.factorial (n+3) : K) * hpExponentCoeff g₂ (n+3) := by
  rw [hpExponentCoeff_clear, map_neg]
  exact (hpExponentCoeff_clear g₂ (n+1)).symm

#print axioms hpExponentCoeff_start
#print axioms hpExponentCoeff_step
end
end Q484.Native1421
