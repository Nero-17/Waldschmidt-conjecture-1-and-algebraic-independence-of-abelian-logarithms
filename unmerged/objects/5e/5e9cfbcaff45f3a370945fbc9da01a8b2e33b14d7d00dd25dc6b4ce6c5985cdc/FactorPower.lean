import Q484.HeightComplex.Factor
import Q484.Smooth.SimplexMass

namespace Q484.Height.ComplexFactor
open MvPolynomial Q484.Smooth
noncomputable section

variable {V J : Type*} [Fintype J]

def signedPower (u v : V) : ℤ → MvPolynomial V ℂ
  | .ofNat n => X u ^ n
  | .negSucc n => X v ^ (n + 1)

theorem signedPower_eval (u v : V) (x : V → ℂ) (hv : x v = (x u)⁻¹) (n : ℤ) :
    eval x (signedPower u v n) = x u ^ n := by
  cases n with
  | ofNat n => simp [signedPower]
  | negSucc n =>
    rw [signedPower, map_pow, eval_X, hv, inv_pow, zpow_negSucc]

theorem signedPower_degree (u v : V) (n : ℤ) :
    (signedPower u v n).totalDegree ≤ n.natAbs := by
  cases n <;> rw [signedPower] <;> exact (totalDegree_pow _ _).trans (by simp)

theorem signedPower_mass (u v : V) (n : ℤ) :
    simplexMass (signedPower u v n) ≤ 1 := by
  have bound (i : V) (d : ℕ) : simplexMass ((X i : MvPolynomial V ℂ) ^ d) ≤ 1 :=
    (simplexMass_pow _ _).trans (pow_le_one₀ (simplexMass_nonneg _) (simplexMass_X _))
  cases n <;> rw [signedPower] <;> apply bound

def torusPoly (u v : J → V) (h : J → ℤ) :=
  ∏ j, signedPower (u j) (v j) (h j)

theorem torusPoly_degree (u v : J → V) (h : J → ℤ) :
    (torusPoly u v h).totalDegree ≤ ∑ j, (h j).natAbs :=
  (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun _ _ => signedPower_degree _ _ _)

theorem torusPoly_mass (u v : J → V) (h : J → ℤ) :
    simplexMass (torusPoly u v h) ≤ 1 := by
  unfold torusPoly
  exact (simplexMass_prod _ _).trans (Finset.prod_le_one₀
    (fun _ _ => simplexMass_nonneg _) (fun _ _ => signedPower_mass _ _ _))

theorem torusPoly_eval (u v : J → V) (h : J → ℤ) (x : V → ℂ)
    (hv : ∀ j, x (v j) = (x (u j))⁻¹) :
    eval x (torusPoly u v h) = ∏ j, x (u j) ^ h j := by
  rw [torusPoly, map_prod]
  exact Finset.prod_congr rfl fun j _ => signedPower_eval _ _ _ (hv j) _

theorem factor_row_poly (A B : ℂ) (h : J → ℤ) (q F γ : J → ℂ) (z t ζ : ℂ)
    (hne : ∀ j, F j ≠ 0) (u v : J → V) (x : V → ℂ)
    (hu : ∀ j, x (u j) = torusY F q γ t j) (hv : ∀ j, x (v j) = (x (u j))⁻¹) :
    Complex.exp (A * z + B * t + ∑ j, (h j : ℂ) * γ j) =
      eval x (torusPoly u v h) * Complex.exp (adjustedB B h q * (t - ζ)) *
        elliptic A B h q F z ζ := by
  rw [torusPoly_eval _ _ _ _ hv, factor_row A B h q F γ z t ζ hne]
  simp only [hu]

end
end Q484.Height.ComplexFactor

