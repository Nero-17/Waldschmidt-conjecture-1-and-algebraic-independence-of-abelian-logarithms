import JPackFlexInitialFrame
namespace Q484.Katz
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

set_option maxHeartbeats 1800000 in
theorem flexJetInitial (δ a s e : K) (hs : s ≠ 0) (n : ℕ) :
    let h := (2 : K)^n
    let u := δ/h
    let x := flexX u a h
    let D := flexJetD u a h
    let A := entry77GaugeA x
    let φ := algebraMap K (entry77Ring u)
    ∀ Y : Matrix (Fin 2) (Fin 2) (entry77Ring u),
      Y.map (entry77Center u) = 1 →
      Y.map D = φ h • (!![A 0 0,(φ s)^2*A 0 1;(φ (s⁻¹))^2*A 1 0,A 1 1] * Y) →
      let Z := !![φ (s⁻¹),0;0,φ s] * Y * !![φ s,0;0,φ (s⁻¹)]
      let T := entry77GaugeU x * Z * !![1,0;φ (e-entry77Center u (entry77GaugeR x)),1]
      T.map (entry77Center u) = !![1,0;e,1] ∧
        T.map D = φ h • (!![0,1;-(x*(x-1)),0] * T) := by
  intro h u x D A φ Y hY hy Z T
  have hh : h ≠ 0 := pow_ne_zero n (by norm_num)
  have hz := (flexJetRestore δ a s hs n Y hY hy).2.2.1
  have hrest := flex_restore D (flexJetD_prod u a h) (φ s) (φ (s⁻¹)) (φ h)
    (by rw [← map_mul,mul_inv_cancel₀ hs,map_one])
    (flexJetD_dc u a h s) (flexJetD_dc u a h (s⁻¹)) A Y hy
  exact flex_initial_frame u a h e hh Z hz hrest

end Q484.Katz
