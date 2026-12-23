import JMapBridgeN6PowerGrowthEnvelope
import JMapBridgeN6RadialMassDegree

namespace Q484.PackSeven
open Filter Q484.Scales Q484.Height Q484.PositiveSection MvPolynomial
open Q484.Arch Q484.Smooth
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/- N6Jet 在 TeX 868 的系数取整处调用 n6CoeffFactoredOperator。
   实际构造须回填 S、Z、Y 及次数界，各 W 的支撑、系数和半径预算，
   指定行 NZ、NY、BZ、BY 及数值比较。由原截面估计提供 hsize、hs，
   原函数级数提供 ha，增长参数由同层尺度界给出。q 在全部图之前固定。 -/
theorem n6CoeffFactoredOperator {m aux : ℕ → ℕ} (scale : PaperScale m aux)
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
        (∀ r l, ∃ (D₀ N : ℕ) (B : ℝ), 0 ≤ B ∧
          (W r l).totalDegree ≤ D₀ ∧ (W r l).support.card ≤ N ∧
          (∀ e ∈ (W r l).support, ‖(W r l).coeff e‖ ≤ B) ∧
          (N : ℝ) * B ≤ R^w) →
      ∀ r : ι, 0 < rad → rad ≤ 1 → 1/rad ≤ 2^(h j) →
      ∀ (A : ℝ), 0 ≤ A →
      let s := fun x => eval (chart r x) (S r)
      let z := fun x => eval (chart r x) (Z r)
      let y := fun x => eval (chart r x) (Y r)
      ∀ (f : (Fin n → ℂ) → ℂ) (a : (Fin n → ℕ) → ℂ),
        ∀ (NZ NY : ℕ) (BZ BY : ℝ), 0 ≤ BZ → 0 ≤ BY →
        (Z r).support.card ≤ NZ → (Y r).support.card ≤ NY →
        (∀ e ∈ (Z r).support, ‖(Z r).coeff e‖ ≤ BZ) →
        (∀ e ∈ (Y r).support, ‖(Y r).coeff e‖ ≤ BY) →
        (NZ:ℝ)*BZ*(max 1 (R^w))^(Z r).totalDegree +
          (NY:ℝ)*BY*(max 1 (R^w))^(Y r).totalDegree ≤ (H j:ℝ)*Real.log 2 →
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
  filter_upwards [n6PowerGrowthJetOperator scale p q d hpq K hK H L T h J
    hH hL hT hh hJ C w n σ hn] with j run
  intro R M D bits
  obtain ⟨lo,hi,loss,rounding⟩ := run
  refine ⟨lo,hi,loss,?_⟩
  intro F idx inst ρ i hi' S Z Y hS hZY P
  obtain ⟨degree,q₀,hq,op⟩ := rounding ρ i hi' S Z Y hS hZY
  refine ⟨degree,q₀,hq,?_⟩
  intro W rad chart hW r hr hr' hrad A hA s z y f a NZ NY BZ BY hBZ hBY
    hNZ hNY coeffZ coeffY budget hsize hs ha
  have massW (r' : idx) (l : σ) : n6RadialMass (W r' l) rad ≤ R^w := by
    obtain ⟨D₀,N,B,hB,hD,hN,coeff,le⟩ := hW r' l
    exact (n6RadialMassChart (W r' l) D₀ hD rad hr.le hr' N B hB hN coeff).trans le
  have pos : 0 ≤ R^w := pow_nonneg (smoothR_pos (m j)).le w
  have mz := n6RadialMassCard (Z r) (Z r).totalDegree le_rfl (R^w) pos NZ BZ hBZ hNZ coeffZ
  have my := n6RadialMassCard (Y r) (Y r).totalDegree le_rfl (R^w) pos NY BY hBY hNY coeffY
  exact op W rad massW r hr hr' hrad A hA f a ((add_le_add mz my).trans budget) hsize hs ha

#print axioms n6CoeffFactoredOperator
end Q484.PackSeven
