import Q484.MixedFull.JetConvolution
import Q484.HeightFull.ChosenIdealWord

namespace Q484.Signed.Direct
open Q484.Mixed Q484.HeightGrid NumberField
open scoped Classical
variable {F V T : Type} [Field F] [NumberField F] {n : ℕ}
    {D E : Ideal (𝓞 F)} {j : Fin n → ℕ}

theorem jetConvolution_ideal {P Q : (Fin n → ℕ) → MvPolynomial V F}
    (hp : ∀ i ≤ j, gridIdealClear D (P i))
    (hq : ∀ i ≤ j, gridIdealClear E (Q i)) :
    gridIdealClear (D * E) (jetConvolution P Q j) := by
  unfold jetConvolution
  exact gridIdealClear.sum _ _ _ fun i hi =>
    (hp (j-i) (fun t => Nat.sub_le (j t) (i t))).mul (hq i (Finset.mem_Iic.mp hi))

theorem jetConvolution_sum_ideal {P Q : T → (Fin n → ℕ) → MvPolynomial V F}
    (s : Finset T) (hp : ∀ t ∈ s, ∀ i ≤ j, gridIdealClear D (P t i))
    (hq : ∀ t ∈ s, ∀ i ≤ j, gridIdealClear E (Q t i)) :
    gridIdealClear (D * E) (∑ t ∈ s, jetConvolution (P t) (Q t) j) :=
  gridIdealClear.sum _ _ _ fun t ht => jetConvolution_ideal (hp t ht) (hq t ht)

#print axioms jetConvolution_ideal
#print axioms jetConvolution_sum_ideal
end Q484.Signed.Direct
