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
  have jj : J * J = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J,entry77Sign,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  have lr : L*R = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L,R,Matrix.mul_apply,Fin.sum_univ_two,hs,Matrix.one_apply]
  have rl := mul_eq_one_comm.mp lr
  have comm : J*(L*B*R)*J = L*(J*B*J)*R := by
    have jl : J*L=L*J := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [L,J,entry77Sign,Matrix.mul_apply,Fin.sum_univ_two]
    have rj : R*J=J*R := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [R,J,entry77Sign,Matrix.mul_apply,Fin.sum_univ_two]
    simp only [Matrix.mul_assoc]
    rw [rj,← Matrix.mul_assoc J L,jl,Matrix.mul_assoc]
  have hi : Y.map (entry77Endpoint u)*(J*B*J)=1 := by
    have mid := mul_eq_one_comm.mp h₀
    rw [he]
    unfold B
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc J J,jj,one_mul,
      ← Matrix.mul_assoc (traceGauge d₀),trace_gauge_mul_neg,one_mul,
      ← Matrix.mul_assoc W₀,mid,one_mul,
      ← Matrix.mul_assoc P₁,h₁,one_mul,
      ← Matrix.mul_assoc (traceGauge (-d₁)),trace_gauge_neg_mul,one_mul,jj]
  constructor
  · unfold Z φ
    rw [flex_restore_eval]
    exact flex_restore_initial s (s⁻¹) (mul_inv_cancel₀ hs) _ hY
  · unfold Z φ
    rw [flex_restore_eval,comm]
    have cancel (A C : Matrix (Fin 2) (Fin 2) K) (hac : A*C=1) :
        L*A*R*(L*C*R)=1 := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc R L,rl,one_mul,← Matrix.mul_assoc A C,hac,one_mul,lr]
    exact cancel _ _ hi

end Q484.Katz
