import Q484.HeightFull.ChosenKernelBound
namespace Q484.Signed.Direct
open NumberField
open scoped NumberField
theorem chosenKernelBase {F : Type} [Field F] [NumberField F]
    (g₂ : F) (p : ℕ) [hp : Fact p.Prime] :
    ∃ b : ℕ, 0 < b ∧ IsIntegral ℤ ((b:F)*(g₂/2)) ∧
      1 ≤ (p:ℝ)^(b+1) ∧
      ∀ {E K : Type} [Field E] [CharZero E] [NormedField K] [CharZero K] [IsUltrametricDist K]
        [NormedAlgebra ℚ_[p] K] (ι : F →+* E) (σ : E →+* K) (i : ℕ) (m : Fin 3 →₀ ℕ),
      ‖σ ((psiHKernel (ι g₂) i).coeff m)‖ ≤ ((p:ℝ)^(b+1))^(i+1) := by
  obtain ⟨b,hb,a,ha,_⟩ :=
    NumberField.exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow (g₂/2)
  have hg : IsIntegral ℤ ((b:F)*(g₂/2)) := by
    rw [ha]
    exact a.property
  refine ⟨b,Nat.pos_of_ne_zero hb,hg,one_le_pow₀ (by exact_mod_cast hp.out.one_lt.le),?_⟩
  intro E K _ _ _ _ _ _ ι σ i m
  apply psiHKernel_coeff_bound p σ b (ι g₂) (Nat.pos_of_ne_zero hb) _ i m
  have hi : IsIntegral ℤ (ι ((b:F)*(g₂/2))) := IsIntegral.map ι.toIntAlgHom hg
  simpa only [map_mul,map_natCast,map_div₀,map_ofNat] using hi
#print axioms chosenKernelBase
end Q484.Signed.Direct
