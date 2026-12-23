import JMapBridgeN6PaperDyadicBits

namespace Q484.PackSeven
open Filter Q484.Scales Q484.Height Q484.PositiveSection MvPolynomial

/- N6Dyadic 在原文 868 的 Taylor 截断之后调用 n6RoundedFamilyOnTori。
原链须以实际 m、aux、h、C、w、d、σ、ρ 和 i 实例化，由 N6Taylor 给 P 的
总度与系数质量界，由同图 N6Den 给 Z 的边界范数上界。将同一 q 送入 N6Jet 的
最后一差 P − map ρ q，另须验证该差的级数表示、绝对收敛及 B 的预算。 -/
theorem n6RoundedFamilyOnTori {m aux : ℕ → ℕ} (h : PaperScale m aux)
    (C w d : ℕ) (σ : Type*) [Fintype σ] :
    ∀ᶠ j in atTop,
      let R := smoothR (m j)
      let M := ⌈(m j:ℝ)*R^(d+1)⌉₊
      let D := C*(M+1)
      let b := familyBits (m j) M
      D*(Fintype.card σ+w*⌈Real.logb 2 R⌉₊)+1+M/2+1 ≤ b ∧
      (b:ℝ) ≤ (m j:ℝ)*R^(d+3) ∧
      2/(2:ℝ)^b * (((D:ℝ)+1)^Fintype.card σ * (R^w)^D) ≤ (1/2:ℝ)^(M/2+1) ∧
      ∀ {F ι : Type*} [Field F] (ρ : F →+* ℂ) (i : F), ρ i = Complex.I →
      ∀ P : ι → MvPolynomial σ ℂ, (∀ r, (P r).totalDegree ≤ D) →
      ∃ q : ι → MvPolynomial σ F, (∀ r,
        (q r).support ⊆ (P r).support ∧ (q r).totalDegree ≤ (P r).totalDegree ∧
        (∀ e, ∃ a c : ℤ, (2:F)^b * (q r).coeff e = (a:F) + (c:F)*i) ∧
        (∀ e, ‖ρ ((q r).coeff e) - (P r).coeff e‖ ≤ 2/(2:ℝ)^b) ∧
        (∀ τ : F →+* ℂ, (∑ e ∈ (q r).support, ‖τ ((q r).coeff e)‖) ≤
          (∑ e ∈ (P r).support, ‖(P r).coeff e‖) +
            (P r).support.card * (2/(2:ℝ)^b)) ∧
        (∀ W : (σ →₀ ℕ) → ℂ,
          ‖(∑ e ∈ (q r).support, ρ ((q r).coeff e) * W e) -
            ∑ e ∈ (P r).support, (P r).coeff e * W e‖ ≤
              2/(2:ℝ)^b * ∑ e ∈ (P r).support, ‖W e‖) ∧
        ∀ z : σ → ℂ, (∀ l, ‖z l‖ ≤ R^w) →
          ‖eval z (MvPolynomial.map ρ (q r)) - eval z (P r)‖ ≤ (1/2:ℝ)^(M/2+1)) ∧
      ∀ (n B : ℕ), B ≤ M/2 →
        ∀ Z : ι → (Fin n → ℂ) → σ → ℂ,
          (∀ r (z : Fin n → ℂ), (∀ k, ‖z k‖ = 1) → ∀ l, ‖Z r z l‖ ≤ R^w) →
          ∀ r (z : Fin n → ℂ), (∀ k, ‖z k‖ = 1) →
            ‖eval (Z r z) (P r) - eval (Z r z) (MvPolynomial.map ρ (q r))‖ ≤
              (2 : ℝ)^(-(B : ℤ)) := by
  filter_upwards [n6PaperDyadicBits h C w d σ] with j hj
  intro R M D b
  obtain ⟨lo,hi,loss,rounding⟩ := hj
  refine ⟨lo,hi,loss,?_⟩
  intro F ι inst ρ i hi' P hP
  obtain ⟨q,hq⟩ := rounding ρ i hi' P hP
  refine ⟨q,hq,?_⟩
  intro n B hB Z hZ r z hz
  obtain ⟨_,_,_,_,_,_,ev⟩ := hq r
  rw [norm_sub_rev]
  refine (ev (Z r z) (hZ r z hz)).trans ?_
  change (1/2 : ℝ)^(M/2+1) ≤ (2 : ℝ)^(-(B : ℤ))
  rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (hB.trans (Nat.le_succ _)))

#print axioms n6RoundedFamilyOnTori
end Q484.PackSeven
