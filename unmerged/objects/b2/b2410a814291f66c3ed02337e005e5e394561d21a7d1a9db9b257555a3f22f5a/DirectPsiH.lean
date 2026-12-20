import Q484.SignedFull.DirectPsiHom
import Q484.HeightFull.ChosenTotalIndex
import Q484.HeightFull.ChosenGeneratorField
import Q484.HeightFull.HJetDerivation

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal MvPolynomial
noncomputable section
variable {I J F : Type} [Field F] [CharZero F]

/-- Coordinates in the order b, X, Y. -/
def psiHZ (g₂ : F) (_ : Fin 1) : Fin 3 → MvPolynomial (Fin 3) F :=
  ![X 1, X 2, 6 * (X 1 * X 1) - C (g₂/2)]

/-- Coefficient of q^(k+1) in the logarithmic kernel. -/
def psiHKernel (g₂ : F) : ℕ → MvPolynomial (Fin 3) F
  | 0 => -X 0
  | k+1 => -(C (((k+2).factorial : F)⁻¹) *
      (hjetField (psiHZ g₂) 0)^[k] (X 1))

def psiHExponent (g₂ : F)
    (W : Fin 3 → ChosenTotalSeries I J (ChosenGenerator I J) F) (j : I) :
    ChosenTotalSeries I J (ChosenGenerator I J) F :=
  PowerSeries.mk fun n => ∑ k ∈ Finset.range n,
    (X (.inl (.inl (j,0))))^(k+1) * PowerSeries.coeff (n-(k+1))
      (eval₂Hom ((PowerSeries.C.comp C).comp C) W (psiHKernel g₂ k))

@[simp] theorem psiHExponent_zero (g₂ : F)
    (W : Fin 3 → ChosenTotalSeries I J (ChosenGenerator I J) F) (j : I) :
    PowerSeries.constantCoeff (psiHExponent g₂ W j) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, psiHExponent, PowerSeries.coeff_mk]
  simp

theorem psiHExponent_homogeneous (g₂ : F)
    (W : Fin 3 → ChosenTotalSeries I J (ChosenGenerator I J) F) (j : I)
    (hw : ∀ i h, (PowerSeries.coeff h (W i)).IsHomogeneous h) (n : ℕ) :
    (PowerSeries.coeff n (psiHExponent g₂ W j)).IsHomogeneous n := by
  rw [psiHExponent, PowerSeries.coeff_mk]
  apply IsHomogeneous.sum
  intro k hk
  have ht : k < n := Finset.mem_range.mp hk
  have hx := isHomogeneous_X (MvPolynomial (ChosenGenerator I J) F)
    (.inl (.inl (j,0)) : MarkParam I J)
  have he := psiHom_eval C W hw (psiHKernel g₂ k) (n-(k+1))
  simpa only [mul_one, one_mul, Nat.add_sub_of_le ht] using (hx.pow (k+1)).mul he

#print axioms psiHExponent_homogeneous
end
end Q484.Signed.Direct
