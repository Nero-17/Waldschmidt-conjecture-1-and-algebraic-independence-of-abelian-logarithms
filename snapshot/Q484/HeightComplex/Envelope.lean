import Q484.QuantFull.DyadicTowerHeight
import Q484.Smooth.Principal

namespace Q484.Height
open NumberField Q484.Local Q484.Smooth Q484.AddChange Q484.QuantTheta MvPolynomial
open scoped Classical
variable {ι σ F : Type} [Field F] [NumberField F]

theorem gaussianDyadic_envelope_sq (i : F) (hi : i^2 = -1)
    (bits : ℕ) (q : ι → MvPolynomial σ F) {H : ℝ}
    (hH : 0 ≤ H)
    (hd : ∀ u e, ∃ a b : ℤ, (2:F)^bits * (q u).coeff e = (a:F) + (b:F)*i)
    (ha : ∀ (ψ : F →+* ℂ) u e, ‖ψ ((q u).coeff e)‖ ≤ Real.exp H) :
    jointEnvelope (K := F) (fun z => ∃ u m, (q u).coeff m = z) (H + bits * Real.log 2) ∧
    (∀ u m, IdealClears (Ideal.span {((2:𝓞 F)^bits)}) ((q u).coeff m)) ∧
    0 < (2:ℕ)^bits ∧
    (∀ u m, IsIntegral ℤ ((↑((2:ℕ)^bits) : F) * (q u).coeff m)) := by
  have hInt : IsIntegral ℤ i := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [hi]
    exact isIntegral_one.neg
  have hc : ∀ u m, IsIntegral ℤ ((↑((2:ℕ)^bits) : F) * (q u).coeff m) := by
    intro u m
    obtain ⟨a,b,h⟩ := hd u m
    rw [Nat.cast_pow, Nat.cast_ofNat, h]
    let S := (integralClosure ℤ F).toSubring
    have hz (n : ℤ) : (n : F) ∈ S := by
      have hn : n • (1 : F) ∈ S := S.toAddSubgroup.zsmul_mem S.one_mem n
      rwa [zsmul_eq_mul, mul_one] at hn
    exact S.add_mem (hz a) (S.mul_mem (hz b) hInt)
  refine ⟨?_, ?_, by positivity, hc⟩
  · refine ⟨fun v => Real.log ((v (↑((2:ℕ)^bits) : F))⁻¹), fun _ => H,
      integerLog_nonneg (2^bits), fun _ => hH, ?_, ?_, ?_⟩
    · rintro v _ ⟨u,a,rfl⟩
      have hp : 0 < v ((2:F)^bits) := v.val.pos (pow_ne_zero bits (by norm_num : (2:F) ≠ 0))
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_log (inv_pos.mpr hp)]
      exact dyadicTowerFinite v bits hi (hd u a)
    · rintro v _ ⟨u,a,rfl⟩
      exact ha v.embedding u a
    · intro s
      rw [coefficientCost, ← Finset.sum_mul, infinite_weight_normalized, one_mul, add_comm H]
      refine add_le_add ((integerCost_le (2^bits) (by positivity) s).trans ?_) le_rfl
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  · intro u m
    have hcast : (2 : 𝓞 F)^bits = (↑((2:ℕ)^bits) : 𝓞 F) := by simp
    rw [hcast]
    apply idealClears_natCast
    exact hc u m

theorem gaussianDyadic_envelope (ρ : F →+* ℂ) (i : F) (hi : ρ i = Complex.I)
    (bits : ℕ) (q : ι → MvPolynomial σ F) {H : ℝ}
    (hH : 0 ≤ H)
    (hd : ∀ u e, ∃ a b : ℤ, (2:F)^bits * (q u).coeff e = (a:F) + (b:F)*i)
    (ha : ∀ (ψ : F →+* ℂ) u e, ‖ψ ((q u).coeff e)‖ ≤ Real.exp H) :
    jointEnvelope (K := F) (fun z => ∃ u m, (q u).coeff m = z) (H + bits * Real.log 2) ∧
    (∀ u m, IdealClears (Ideal.span {((2:𝓞 F)^bits)}) ((q u).coeff m)) ∧
    0 < (2:ℕ)^bits ∧
    (∀ u m, IsIntegral ℤ ((↑((2:ℕ)^bits) : F) * (q u).coeff m)) := by
  apply gaussianDyadic_envelope_sq i _ bits q hH hd ha
  apply ρ.injective
  rw [map_pow, hi, Complex.I_sq, map_neg, map_one]

theorem gaussianDyadic_envelope_map {K : Type} [Field K] [Algebra K F]
    (ρ : K →+* ℂ) (i : K) (hi : ρ i = Complex.I)
    (bits : ℕ) (q : ι → MvPolynomial σ K) {H : ℝ}
    (hH : 0 ≤ H)
    (hd : ∀ u e, ∃ a b : ℤ, (2:K)^bits * (q u).coeff e = (a:K) + (b:K)*i)
    (ha : ∀ (ψ : K →+* ℂ) u e, ‖ψ ((q u).coeff e)‖ ≤ Real.exp H) :
    jointEnvelope (K := F) (fun z => ∃ u m, (MvPolynomial.map (algebraMap K F) (q u)).coeff m = z) (H + bits * Real.log 2) ∧
    (∀ u m, IdealClears (Ideal.span {((2:𝓞 F)^bits)}) ((MvPolynomial.map (algebraMap K F) (q u)).coeff m)) ∧
    0 < (2:ℕ)^bits ∧
    (∀ u m, IsIntegral ℤ ((↑((2:ℕ)^bits) : F) * (MvPolynomial.map (algebraMap K F) (q u)).coeff m)) ∧
    (∀ (ψ : F →+* ℂ) u e, ‖ψ ((MvPolynomial.map (algebraMap K F) (q u)).coeff e)‖ ≤ Real.exp H) ∧
    (∀ u e, ∃ a b : ℤ, (2:F)^bits * (MvPolynomial.map (algebraMap K F) (q u)).coeff e =
      (a:F) + (b:F) * algebraMap K F i) := by
  have hiK : i^2 = -1 := by
    apply ρ.injective
    rw [map_pow, hi, Complex.I_sq, map_neg, map_one]
  have hiF : (algebraMap K F i)^2 = -1 := by rw [← map_pow, hiK, map_neg, map_one]
  have hdF : ∀ u e, ∃ a b : ℤ, (2:F)^bits * (MvPolynomial.map (algebraMap K F) (q u)).coeff e =
      (a:F) + (b:F) * algebraMap K F i := by
    intro u e
    obtain ⟨a,b,h⟩ := hd u e
    refine ⟨a,b,?_⟩
    simpa only [MvPolynomial.coeff_map, map_mul, map_pow, map_ofNat, map_add, map_intCast]
      using congrArg (algebraMap K F) h
  have haF : ∀ (ψ : F →+* ℂ) u e,
      ‖ψ ((MvPolynomial.map (algebraMap K F) (q u)).coeff e)‖ ≤ Real.exp H := by
    intro ψ u e
    rw [MvPolynomial.coeff_map]
    exact ha (ψ.comp (algebraMap K F)) u e
  obtain ⟨he,hc,hp,hint⟩ := gaussianDyadic_envelope_sq _ hiF bits
    (fun u => MvPolynomial.map (algebraMap K F) (q u)) hH hdF haF
  exact ⟨he,hc,hp,hint,haF,hdF⟩

end Q484.Height
