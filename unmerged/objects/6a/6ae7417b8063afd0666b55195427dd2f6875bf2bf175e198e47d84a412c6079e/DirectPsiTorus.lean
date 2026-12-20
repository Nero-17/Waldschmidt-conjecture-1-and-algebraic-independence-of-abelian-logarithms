import Q484.SignedFull.DirectPsiH
import Q484.SignedFull.DirectPsiExp

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal MvPolynomial
noncomputable section
variable {I J F : Type} [Field F] [CharZero F]
variable (g₂ : F) (n₀ : ℕ) (W : Fin 3 → ChosenTotalSeries I J (ChosenGenerator I J) F)
    (col : J → I) (j : J)

def psiTorusExponent : ChosenTotalSeries I J (ChosenGenerator I J) F :=
  PowerSeries.C (C (C (n₀ : F) * X (.inl ())) * X (.inl (.inr j))) * PowerSeries.X +
    psiHExponent g₂ W (col j)

@[simp] theorem psiTorusExponent_zero :
    PowerSeries.constantCoeff (psiTorusExponent g₂ n₀ W col j) = 0 := by
  simp [psiTorusExponent]

theorem psiTorusExponent_homogeneous
    (hw : ∀ i h, (PowerSeries.coeff h (W i)).IsHomogeneous h) (n : ℕ) :
    (PowerSeries.coeff n (psiTorusExponent g₂ n₀ W col j)).IsHomogeneous n := by
  rw [psiTorusExponent, map_add]
  refine IsHomogeneous.add ?_ (psiHExponent_homogeneous g₂ W (col j) hw n)
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  split
  · next h => subst n; rw [mul_one]; exact isHomogeneous_C_mul_X _ _
  · rw [mul_zero]; exact isHomogeneous_zero _ _ _

def psiTorusExp (sign : Bool) : ChosenTotalSeries I J (ChosenGenerator I J) F :=
  psiExp (if sign then psiTorusExponent g₂ n₀ W col j else -psiTorusExponent g₂ n₀ W col j)

theorem psiTorusExp_homogeneous (sign : Bool)
    (hw : ∀ i h, (PowerSeries.coeff h (W i)).IsHomogeneous h) (n : ℕ) :
    (PowerSeries.coeff n (psiTorusExp g₂ n₀ W col j sign)).IsHomogeneous n := by
  have h := psiTorusExponent_homogeneous g₂ n₀ W col j hw
  have h0 := psiTorusExponent_zero g₂ n₀ W col j
  cases sign
  · exact psiExp_neg_homogeneous _ h0 h n
  · exact psiExp_homogeneous _ h0 h n

theorem psiTorusExp_mul_neg :
    psiTorusExp g₂ n₀ W col j true * psiTorusExp g₂ n₀ W col j false = 1 :=
  psiExp_mul_neg _ (psiTorusExponent_zero g₂ n₀ W col j)

#print axioms psiTorusExp_homogeneous
#print axioms psiTorusExp_mul_neg
end
end Q484.Signed.Direct
