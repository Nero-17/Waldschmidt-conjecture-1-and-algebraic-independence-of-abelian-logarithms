import Q484.HeightComplex.Envelope
import Q484.ReceivingFull.MarkedDyadic

namespace Q484.HeightFull
open Q484.Local Q484.Height Q484.ReceivingFull MvPolynomial
variable {K F L U I V : Type} [Field K] [Field F] [Algebra K F]
    [NormedField L] [IsUltrametricDist L]

theorem hpScaledReceive (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (σ : V → F →+* L) (ρ : K →+* ℂ) (i : K) (hi : ρ i = Complex.I)
    (bits : ℕ) (q : U → MvPolynomial I K)
    (hd : ∀ u e, ∃ a b : ℤ, (2:K)^bits * (q u).coeff e = (a:K) + (b:K)*i) :
    ∀ v u m, ‖σ v ((MvPolynomial.map (algebraMap K F) (q u)).coeff m)‖ ≤ (2:ℝ)^bits := by
  have hiK : i^2 = -1 := by
    apply ρ.injective
    rw [map_pow, hi, Complex.I_sq, map_neg, map_one]
  intro v u m
  rw [MvPolynomial.coeff_map]
  exact marked_dyadic_bound p ((σ v).comp (algebraMap K F)) hiK bits (hd u m)

theorem hpScaledProjective [NumberField F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (σ : V → F →+* L) (ρ : K →+* ℂ) (i : K) (hi : ρ i = Complex.I)
    (bits : ℕ) (q : U → MvPolynomial I K) {d : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hdeg : ∀ u, (q u).totalDegree ≤ d)
    (hd : ∀ u e, ∃ a b : ℤ, (2:K)^bits * (q u).coeff e = (a:K) + (b:K)*i)
    (ha : ∀ (ψ : K →+* ℂ) u e, ‖ψ ((q u).coeff e)‖ ≤ Real.exp H) :
    let Q := fun u => MvPolynomial.map (algebraMap K F) (q u)
    let B := H + bits * Real.log 2
    (∀ u, (Q u).totalDegree ≤ d) ∧
    jointEnvelope (K := F) (fun z => ∃ u m, (Q u).coeff m = z) B ∧
    (∀ (ψ : F →+* ℂ) u m, ‖ψ ((Q u).coeff m)‖ ≤ Real.exp B) ∧
    (∀ v u m, ‖σ v ((Q u).coeff m)‖ ≤ Real.exp B) ∧ 0 ≤ B := by
  intro Q B
  obtain ⟨hj,_,_,_,ha',_⟩ := gaussianDyadic_envelope_map (F:=F) ρ i hi bits q hH hd ha
  have hb : 0 ≤ (bits:ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  refine ⟨?_,hj,?_,?_,add_nonneg hH hb⟩
  · intro u
    unfold Q MvPolynomial.totalDegree
    rw [support_map_of_injective _ (algebraMap K F).injective]
    exact hdeg u
  · exact fun ψ u m => (ha' ψ u m).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right hb))
  · intro v u m
    refine (hpScaledReceive p σ ρ i hi bits q hd v u m).trans ?_
    have h : (2:ℝ)^bits = Real.exp ((bits:ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]
    rw [h]
    exact Real.exp_le_exp.mpr (le_add_of_nonneg_left hH)

#print axioms hpScaledReceive
#print axioms hpScaledProjective
end Q484.HeightFull
