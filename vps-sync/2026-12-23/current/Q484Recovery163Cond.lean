import JPackFlexJetInitial
namespace Q484.Katz
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

set_option maxHeartbeats 1800000 in
theorem flexJetFrame (δ a s e : K) (hs : s ≠ 0) (n : ℕ) :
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
      let diff := fun f => φ (h⁻¹) * D f
      (∀ j : Fin 2, diff (T 0 j) = T 1 j ∧ diff (diff (T 0 j)) = -(x*(x-1))*T 0 j) ∧
      entry77Center u (T 0 0) = 1 ∧ entry77Center u (T 0 1) = 0 ∧
      entry77Center u (diff (T 0 0)) = e ∧ entry77Center u (diff (T 0 1)) = 1 := by
  intro h u x D A φ Y hY hy Z T diff
  obtain ⟨hc, hd⟩ := flexJetInitial δ a s e hs n Y hY hy
  change T.map (entry77Center u) = !![1,0;e,1] at hc
  change T.map D = φ h • (!![0,1;-(x*(x-1)),0] * T) at hd
  have hn : h ≠ 0 := pow_ne_zero n (by norm_num)
  have normalized : T.map diff = !![0,1;-(x*(x-1)),0] * T := by
    have scale : T.map diff = φ (h⁻¹) • T.map D := by
      apply Matrix.ext
      intro i j
      rfl
    rw [scale]
    rw [hd, smul_smul, ← map_mul, inv_mul_cancel₀ hn, map_one, one_smul]
  have top (j : Fin 2) : diff (T 0 j) = T 1 j := by
    simpa [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M => M 0 j) normalized
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    refine ⟨top j, ?_⟩
    rw [top j]
    simpa [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M => M 1 j) normalized
  · exact congrArg (fun M => M 0 0) hc
  · exact congrArg (fun M => M 0 1) hc
  · rw [top]
    exact congrArg (fun M => M 1 0) hc
  · rw [top]
    exact congrArg (fun M => M 1 1) hc

end Q484.Katz
