import Q484.SignedFull.SinglePaidRootFamily32

namespace Q484.CompareFull.Split
open Q484.Height Q484.HeightGrid Q484.HeightFull Q484.Crystal Q484.Readout
variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra L F]
    {N d : ℕ} [NeZero N]
local notation "Y" => Multiplicative (Fin d → ZMod N)

theorem singlePaidOrbitCoeff36 (β : F →ₐ[ℚ] ℂ)
    (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (ζ : F) (χ : Y → Y →* Fˣ) (changeRoot : (F →ₐ[ℚ] ℂ) → (ZMod N ≃+ ZMod N))
    (hv : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (hz : ((root ((changeRoot β).symm 1)).val.toMul : F) = ζ)
    (hr : ∀ (σ : F →ₐ[ℚ] ℂ) t, σ ((root t).val.toMul : F) =
      Complex.exp ((↑(changeRoot σ t).val : ℂ) * (2 * Real.pi * Complex.I / (N:ℂ))))
    {B : Type} [Monoid B] (move : Y → B) (chars : (F →ₐ[ℚ] ℂ) → B → B →* Fˣ)
    (base : ∀ x y, chars β (move x) (move y) = χ x y)
    (γ : F ≃ₐ[L] F) (σ : F →ₐ[ℚ] ℂ) (hσ : ∀ a, σ a = β (γ a))
    {A : Type} (s : Finset A) (coeff : A → F) (x y : A → Y) :
    σ (∑ i ∈ s, coeff i * (chars β (move (x i)) (move (y i)) : F)) =
      ∑ i ∈ s, β (γ (coeff i)) *
        Complex.exp ((↑(changeRoot β (chosenRootAction root γ ((changeRoot β).symm 1))).val : ℂ) *
          (2 * Real.pi * Complex.I / (N:ℂ))) ^ (dotProduct (x i).toAdd (y i).toAdd).val := by
  obtain ⟨act,_,eval⟩ := singlePaidRoots30 β root ζ χ changeRoot hv hz hr γ σ hσ
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_mul, hσ (coeff i), base (x i) (y i), eval (x i) (y i), act]

#print axioms singlePaidOrbitCoeff36
end Q484.CompareFull.Split
