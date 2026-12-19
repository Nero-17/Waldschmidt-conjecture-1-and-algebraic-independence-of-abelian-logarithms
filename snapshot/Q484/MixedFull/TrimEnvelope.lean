import Q484.AddChange.Linear
import Q484.AddChange.LetterSum

namespace Q484.Mixed
open Q484.Local Q484.AddChange MvPolynomial

variable {F V Ω I R S : Type} [Field F] [Fintype I]
    (raw : Ω → Matrix R I (MvPolynomial V F)) (trim : Matrix I S F)

theorem trimCoefficient (u : Ω) (i : R) (j : S) (d : V →₀ ℕ) :
    ((raw u * trim.map (C : F →+* MvPolynomial V F) : Matrix R S (MvPolynomial V F)) i j).coeff d =
      ∑ k, (raw u i k).coeff d * trim k j := by
  classical
  have hm (q : MvPolynomial V F) (x : F) : (q * C x).coeff d = q.coeff d * x := by
    rw [mul_comm, coeff_C_mul, mul_comm]
  change (∑ k, raw u i k * C (trim k j)).coeff d = _
  simp only [MvPolynomial.coeff_sum, hm]

theorem trimEnvelope [NumberField F] {H G : ℝ}
    (hraw : jointEnvelope (fun z => ∃ u i k d, (raw u i k).coeff d = z) H)
    (htrim : jointEnvelope (fun z => ∃ k j, trim k j = z) G) :
    jointEnvelope (fun z => ∃ u i j d,
      ((raw u * trim.map (C : F →+* MvPolynomial V F) : Matrix R S (MvPolynomial V F)) i j).coeff d = z)
      (H + G + Real.log ((Fintype.card I : ℝ) + 1)) := by
  refine (jointEnvelope_linear (X := I) hraw htrim (Fintype.card I)).mono ?_ le_rfl
  rintro _ ⟨u,i,j,d,rfl⟩
  exact ⟨Finset.univ, fun k => (raw u i k).coeff d, fun k => trim k j,
    le_rfl, fun k _ => ⟨u,i,k,d,rfl⟩, fun k _ => ⟨k,j,rfl⟩,
    (trimCoefficient raw trim u i j d).symm⟩

theorem trimArch {A B : ℝ}
    (hraw : ∀ u (σ : F →+* ℂ) i k d, ‖σ ((raw u i k).coeff d)‖ ≤ A)
    (htrim : ∀ (σ : F →+* ℂ) k j, ‖σ (trim k j)‖ ≤ B)
    (u : Ω) (σ : F →+* ℂ) (i : R) (j : S) (d : V →₀ ℕ) :
    ‖σ (((raw u * trim.map (C : F →+* MvPolynomial V F) : Matrix R S (MvPolynomial V F)) i j).coeff d)‖ ≤
      (Fintype.card I : ℝ) * (A * B) := by
  rw [trimCoefficient, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k : I, A * B := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [map_mul, norm_mul]
      exact mul_le_mul (hraw u σ i k d) (htrim σ k j) (norm_nonneg _)
        ((norm_nonneg _).trans (hraw u σ i k d))
    _ = _ := by simp

end Q484.Mixed
