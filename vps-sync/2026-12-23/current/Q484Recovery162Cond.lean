import JPackFlexJetRestore
import JPackFlexJetComparison
namespace Q484.Katz
open Q484.Crystal Q484.CrystalFull
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

set_option maxHeartbeats 1800000 in
theorem flexJetEndpoint (δ s d₀ d₁ : K) (hs : s ≠ 0) (n : ℕ)
    (P₀ W₀ P₁ W₁ : Matrix (Fin 2) (Fin 2) K)
    (h₀ : P₀*W₀ = 1) (h₁ : P₁*W₁ = 1) :
    let u := δ/(2:K)^n
    let φ := algebraMap K (entry77Ring u)
    let J := entry77Sign K
    let L : Matrix (Fin 2) (Fin 2) K := !![s⁻¹,0;0,s]
    let R : Matrix (Fin 2) (Fin 2) K := !![s,0;0,s⁻¹]
    let B := traceGauge (-d₀)*P₀*(W₁*traceGauge d₁)
    ∀ Y : Matrix (Fin 2) (Fin 2) (entry77Ring u),
      Y.map (entry77Center u) = 1 →
      Y.map (entry77Endpoint u) = J * (traceGauge (-d₁)*P₁*(W₀*traceGauge d₀))*J →
      let Z := !![φ (s⁻¹),0;0,φ s] * Y * !![φ s,0;0,φ (s⁻¹)]
      Z.map (entry77Center u) = 1 ∧
      Z.map (entry77Endpoint u) * (J*(L*B*R)*J) = 1 := by
  intro u φ J L R B Y hY he Z
  -- TeX 3290–3295. The two frame inverses are taken in reverse order.
  -- JPackFlexJetUnit uses the determinant of the second conclusion.
  have pair (A C D E : Matrix (Fin 2) (Fin 2) K)
      (ha : A * E = 1) (hc : C * D = 1) : A * C * (D * E) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc A C D, hc, mul_one, ha]
  have first : traceGauge (-d₁) * P₁ * (W₁ * traceGauge d₁) = 1 :=
    pair _ _ _ _ (by rw [trace_gauge_neg_mul]) h₁
  have second : W₀ * traceGauge d₀ * (traceGauge (-d₀) * P₀) = 1 :=
    pair _ _ _ _ (mul_eq_one_comm.mp h₀) (by rw [trace_gauge_mul_neg])
  have frame : traceGauge (-d₁) * P₁ * (W₀ * traceGauge d₀) * B = 1 :=
    pair _ _ _ _ first second
  have lr : L * R = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, R, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, hs]
  have jj : J * J = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, entry77Sign, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have jl : J * L = L * J := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, L, entry77Sign, Matrix.mul_apply, Fin.sum_univ_two]
  have jr : J * R = R * J := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, R, entry77Sign, Matrix.mul_apply, Fin.sum_univ_two]
  have conjugate (A C U V : Matrix (Fin 2) (Fin 2) K)
      (hac : A * C = 1) (huv : U * V = 1) :
      U * A * V * (U * C * V) = 1 := by
    rw [Matrix.mul_assoc U C V]
    exact pair _ _ _ _ (pair _ _ _ _ huv hac) (mul_eq_one_comm.mp huv)
  have signedInv : Y.map (entry77Endpoint u) * (J * B * J) = 1 := by
    rw [he]
    exact conjugate _ _ _ _ frame jj
  constructor
  · unfold Z φ
    rw [flex_restore_eval]
    exact flex_restore_initial s (s⁻¹) (mul_inv_cancel₀ hs) _ hY
  · have swap : J * (L * B * R) * J = L * (J * B * J) * R := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc J L, jl, Matrix.mul_assoc, jr]
    unfold Z φ
    rw [flex_restore_eval, swap]
    exact conjugate _ _ _ _ signedInv lr

end Q484.Katz
