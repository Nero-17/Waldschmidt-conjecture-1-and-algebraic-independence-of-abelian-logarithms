import JPackFlexJetRestore
namespace Q484.Katz
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

set_option maxHeartbeats 1800000 in
theorem flex_initial_frame (u a h e : K) (hh : h ≠ 0)
    (Z : Matrix (Fin 2) (Fin 2) (entry77Ring u))
    (hz : Z.map (entry77Center u) = 1)
    (hy : Z.map (flexJetD u a h) =
      algebraMap K (entry77Ring u) h • (entry77GaugeA (flexX u a h) * Z)) :
    let x := flexX u a h
    let D := flexJetD u a h
    let φ := algebraMap K (entry77Ring u)
    let c := e - entry77Center u (entry77GaugeR x)
    let T := entry77GaugeU x * Z * !![1,0;φ c,1]
    T.map (entry77Center u) = !![1,0;e,1] ∧
      T.map D = φ h • (!![0,1;-(x*(x-1)),0] * T) := by
  intro x D φ c T
  have hg := entry77Gauge_scaled D (flexJetD_prod u a h) (φ h) (φ (h⁻¹))
    (by rw [← map_mul,mul_inv_cancel₀ hh,map_one]) x (flexJetD_dx u a h) Z hy
  have hφ : D (φ c) = 0 := flexJetD_dc u a h c
  have hr (B : Matrix (Fin 2) (Fin 2) (entry77Ring u)) :
      (B * !![1,0;φ c,1]).map D = B.map D * !![1,0;φ c,1] := by
    ext i j
    fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,
      show ∀ b d, D (b*d) = D b*d+b*D d from flexJetD_prod u a h,hφ]
  constructor
  · have hm (B C : Matrix (Fin 2) (Fin 2) (entry77Ring u)) :
        (B*C).map (entry77Center u) = B.map (entry77Center u) * C.map (entry77Center u) := by
      ext i j
      simp only [Matrix.map_apply,Matrix.mul_apply,Fin.sum_univ_two,map_add,map_mul]
    have hc (b : K) : entry77Center u (φ b) = b := (entry77Center u).commutes b
    unfold T
    rw [hm,hm,hz,mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [entry77GaugeU,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,hc,c] <;> ring
  · unfold T
    rw [hr,hg,smul_mul_assoc,mul_assoc]

end Q484.Katz
