import JPackFlexJetConstant
import JPackFlexJetEndpoint
open Q484.Crystal Q484.CrystalFull
namespace Q484.Katz
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

set_option maxHeartbeats 1800000 in
theorem flexJetUnit (δ a s e d₀ d₁ : K) (ha : a ≠ 0) (ha' : a ≠ 1) (hs : s ≠ 0) (n : ℕ)
    (P₀ W₀ P₁ W₁ : Matrix (Fin 2) (Fin 2) K)
    (h₀ : P₀*W₀ = 1) (h₁ : P₁*W₁ = 1) :
    let h := (2 : K)^n
    let u := δ/h
    let x := flexX u a h
    let D := flexJetD u a h
    let A := entry77GaugeA x
    let φ := algebraMap K (entry77Ring u)
    ∀ Y : Matrix (Fin 2) (Fin 2) (entry77Ring u),
      Y.map (entry77Center u) = 1 →
      Y.map D = φ h • (!![A 0 0,(φ s)^2*A 0 1;(φ (s⁻¹))^2*A 1 0,A 1 1] * Y) →
      Y.map (entry77Endpoint u) = entry77Sign K *
        (traceGauge (-d₁)*P₁*(W₀*traceGauge d₀))*entry77Sign K →
      (traceGauge (-d₀)*P₀*(W₁*traceGauge d₁)).det = 1 := by
  intro h u x D A φ Y hY hy he
  let Z := !![φ (s⁻¹),0;0,φ s] * Y * !![φ s,0;0,φ (s⁻¹)]
  let T := entry77GaugeU x * Z * !![1,0;φ (e-entry77Center u (entry77GaugeR x)),1]
  have hw : (T.map (entry77Endpoint u)).det = 1 :=
    flexJetWronskian δ a s e ha ha' hs n Y hY hy
  have hm (M : Matrix (Fin 2) (Fin 2) (entry77Ring u)) :
      (M.map (entry77Endpoint u)).det = entry77Endpoint u M.det := by
    simp only [Matrix.det_fin_two,Matrix.map_apply,map_sub,map_mul]
  have hz : (Z.map (entry77Endpoint u)).det = 1 := by
    rw [hm] at hw ⊢
    unfold T at hw
    rw [Matrix.det_mul,Matrix.det_mul] at hw
    have hl : (entry77GaugeU x).det = 1 := by simp [entry77GaugeU,Matrix.det_fin_two]
    have hr : (!![1,0;φ (e-entry77Center u (entry77GaugeR x)),1] :
        Matrix (Fin 2) (Fin 2) (entry77Ring u)).det = 1 := by simp [Matrix.det_fin_two]
    rwa [hl,hr,one_mul,mul_one] at hw
  have hi := congrArg Matrix.det
    (flexJetEndpoint δ s d₀ d₁ hs n P₀ W₀ P₁ W₁ h₀ h₁ Y hY he).2
  have hl : (!![s⁻¹,0;0,s] : Matrix (Fin 2) (Fin 2) K).det = 1 := by
    simp [Matrix.det_fin_two,hs]
  have hr : (!![s,0;0,s⁻¹] : Matrix (Fin 2) (Fin 2) K).det = 1 := by
    simp [Matrix.det_fin_two,hs]
  have hj : (entry77Sign K).det = -1 := by simp [entry77Sign,Matrix.det_fin_two]
  rw [Matrix.det_mul,hz,one_mul,Matrix.det_mul,Matrix.det_mul,Matrix.det_mul,
    Matrix.det_mul,hl,hr,hj,Matrix.det_one] at hi
  simpa using hi

end Q484.Katz
