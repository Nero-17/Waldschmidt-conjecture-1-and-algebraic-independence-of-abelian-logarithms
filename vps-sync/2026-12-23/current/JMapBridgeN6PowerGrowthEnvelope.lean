import JMapBridgeN6FactoredJetOperator

namespace Q484.PackSeven
open Filter Q484.Scales Q484.Height Q484.PositiveSection MvPolynomial
open Q484.Arch Q484.Smooth

/- N6Jet 第 868 行调用 n6FactoredJetOperator 时，改用下方
n6PowerGrowthJetOperator。待原构造固定 H L T h J，给出共同 K 与 hK、
实际分项界 hH hL hT hh hJ，并按 p q 选 d 消去 hpq。图与截面条件仍在
原算子结论中逐项传入。 -/
theorem n6PowerGrowthEnvelope {m aux : ℕ → ℕ} (scale : PaperScale m aux)
    (p q d : ℕ) (hpq : p + q ≤ d) (K : ℝ) (hK : 1 ≤ K) (H L T h J : ℕ → ℕ)
    (hH : ∀ᶠ j in atTop, (H j : ℝ) ≤ K * m j * smoothR (m j) ^ p)
    (hL : ∀ᶠ j in atTop, (L j : ℝ) ≤ K * m j * smoothR (m j) ^ p)
    (hT : ∀ᶠ j in atTop, (T j : ℝ) ≤ K * m j * smoothR (m j) ^ p)
    (hh : ∀ᶠ j in atTop, (h j : ℝ) ≤ K * smoothR (m j) ^ q)
    (hJ : ∀ᶠ j in atTop, (J j : ℝ) ≤ K * m j * smoothR (m j) ^ p) :
    0 < K^2 ∧
    (∀ᶠ j in atTop, (H j : ℝ) ≤ K^2 * m j * smoothR (m j) ^ d) ∧
    (∀ᶠ j in atTop, (L j : ℝ) ≤ K^2 * m j * smoothR (m j) ^ d) ∧
    (∀ᶠ j in atTop, (T j : ℝ) ≤ K^2 * m j * smoothR (m j) ^ d) ∧
    (∀ᶠ j in atTop, (h j : ℝ) * (J j : ℝ) ≤ K^2 * m j * smoothR (m j) ^ d) ∧
    (∀ᶠ j in atTop, (J j : ℝ) ≤ K^2 * m j * smoothR (m j) ^ d) := by
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hr : ∀ᶠ j in atTop, 1 ≤ smoothR (m j) :=
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)
  have up : ∀ᶠ j in atTop, K * m j * smoothR (m j) ^ p ≤
      K^2 * m j * smoothR (m j) ^ d := by
    filter_upwards [hr] with j hj
    have hk2 : K ≤ K^2 := by nlinarith
    exact mul_le_mul (mul_le_mul_of_nonneg_right hk2 (Nat.cast_nonneg _))
      (pow_le_pow_right₀ hj (show p ≤ d by omega))
      (pow_nonneg (smoothR_pos _).le _) (by positivity)
  refine ⟨pow_pos hk _, (hH.and up).mono fun _ a => a.1.trans a.2,
    (hL.and up).mono fun _ a => a.1.trans a.2,
    (hT.and up).mono fun _ a => a.1.trans a.2, ?_,
    (hJ.and up).mono fun _ a => a.1.trans a.2⟩
  filter_upwards [hh, hJ, hr] with j a b r
  calc
    _ ≤ (K * smoothR (m j) ^ q) * (K * m j * smoothR (m j) ^ p) :=
      mul_le_mul a b (Nat.cast_nonneg _) (mul_nonneg hk.le (pow_nonneg (smoothR_pos _).le _))
    _ = K^2 * m j * smoothR (m j) ^ (p + q) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r hpq) (by positivity)

set_option maxHeartbeats 6000000 in
theorem n6PowerGrowthJetOperator {m aux : ℕ → ℕ} (scale : PaperScale m aux)
    (p q d : ℕ) (hpq : p + q ≤ d) (K : ℝ) (hK : 1 ≤ K) (H L T h J : ℕ → ℕ)
    (hH : ∀ᶠ j in atTop, (H j : ℝ) ≤ K * m j * smoothR (m j) ^ p)
    (hL : ∀ᶠ j in atTop, (L j : ℝ) ≤ K * m j * smoothR (m j) ^ p)
    (hT : ∀ᶠ j in atTop, (T j : ℝ) ≤ K * m j * smoothR (m j) ^ p)
    (hh : ∀ᶠ j in atTop, (h j : ℝ) ≤ K * smoothR (m j) ^ q)
    (hJ : ∀ᶠ j in atTop, (J j : ℝ) ≤ K * m j * smoothR (m j) ^ p)
    (C w n : ℕ) (σ : Type*) [Fintype σ] (hn : 0 < n) :
    ∀ᶠ j in atTop,
      let R := smoothR (m j)
      let M := ⌈(m j:ℝ)*R^(d+1)⌉₊
      let D := C*(M+1)
      let b := familyBits (m j) M
      D*(Fintype.card σ+w*⌈Real.logb 2 R⌉₊)+1+M/2+1 ≤ b ∧
      (b:ℝ) ≤ (m j:ℝ)*R^(d+3) ∧
      2/(2:ℝ)^b * (((D:ℝ)+1)^Fintype.card σ * (R^w)^D) ≤ (1/2:ℝ)^(M/2+1) ∧
      ∀ {F ι : Type*} [Field F] (ρ : F →+* ℂ) (i : F), ρ i = Complex.I →
      ∀ S Z Y : ι → MvPolynomial σ ℂ, (∀ r, (S r).totalDegree ≤ C) →
      (∀ r, (Z r).totalDegree + (Y r).totalDegree ≤ C) →
      let P := fun r => S r * (expPolynomial (Z r) M * expPolynomial (Y r) M)
      (∀ r, (P r).totalDegree ≤ D) ∧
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
      ∀ (W : ι → σ → MvPolynomial (Fin n) ℂ) (rad : ℝ),
        let chart := fun r (x : Fin n → ℂ) l => eval (fun k => (rad : ℂ) * x k) (W r l)
        (∀ r l, n6RadialMass (W r l) rad ≤ R^w) →
      ∀ r : ι, 0 < rad → rad ≤ 1 → 1/rad ≤ 2^(h j) →
      ∀ (A : ℝ), 0 ≤ A →
      let s := fun x => eval (chart r x) (S r)
      let z := fun x => eval (chart r x) (Z r)
      let y := fun x => eval (chart r x) (Y r)
      ∀ (f : (Fin n → ℂ) → ℂ) (a : (Fin n → ℕ) → ℂ),
        n6RadialMass (Z r) (R^w) + n6RadialMass (Y r) (R^w) ≤ (H j:ℝ)*Real.log 2 →
        (∀ x, (∀ k, ‖x k‖ = 1) → A + 4*‖f x‖ ≤ (2:ℝ)^(L j)) →
        (∀ x, (∀ k, ‖x k‖ = 1) → ‖s x - f x‖ ≤ A*(1/2:ℝ)^M) →
        N6JetRadiusSeries rad a f →
        let g := fun x => Complex.exp (z x + y x)
        (∃ b : (Fin n → ℕ) → ℂ, N6JetRadiusSeries rad b g) ∧
        ∀ b : (Fin n → ℕ) → ℂ, N6JetRadiusSeries rad b g →
        let S := jetIndices n (J j)
        let aQ := fun j : Fin n → ℕ =>
          (bind₁ (W r) (MvPolynomial.map ρ (q r))).coeff (Finsupp.equivFunOnFinite.symm j)
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S a * jetMulMatrix S b) -
          Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S aQ)‖ ≤
          (2:ℝ)^(-(T j:ℤ)) := by
  obtain ⟨hk, bH, bL, bT, bProd, bJ⟩ :=
    n6PowerGrowthEnvelope scale p q d hpq K hK H L T h J hH hL hT hh hJ
  exact n6FactoredJetOperator scale C w d n σ hn (K^2) hk H L T h J bH bL bT bProd bJ

#print axioms n6PowerGrowthEnvelope
#print axioms n6PowerGrowthJetOperator
end Q484.PackSeven
