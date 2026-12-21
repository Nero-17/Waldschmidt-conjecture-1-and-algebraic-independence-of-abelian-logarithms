import JActualHeightMarkedGamma
namespace Q484.Height

theorem actualMarkedTorus {K : Type*} [NormedField K] {I : Type*}
    (log σ : K → K) (q t s d : I → K) (dsum : I → I → K)
    (i j : I) (hs : s j ≠ 0) (hi : d i ≠ 0) (hj : d j ≠ 0)
    (hij : dsum i j ≠ 0)
    (vi : ‖σ (q i)‖ = ‖d i‖) (vj : ‖σ (q j)‖ = ‖d j‖)
    (vij : ‖σ (q i + q j)‖ = ‖dsum i j‖) :
    let y := s j * (dsum i j / (d i * d j))
    let split := σ (q i) * σ (q j) / (s j * σ (q i + q j))
    let arg := dsum i j * σ (q i) * σ (q j) / (d i * d j * σ (q i + q j))
    y * split = arg ∧ ‖y * split‖ = 1 ∧ y * split ≠ 0 ∧
      log (y * split) + t i * q j = log arg + t i * q j := by
  intro y split arg
  have hn : σ (q i + q j) ≠ 0 := norm_ne_zero_iff.mp (by rw [vij]; exact norm_ne_zero_iff.mpr hij)
  have e : y * split = arg := by
    unfold y split arg
    field_simp
    <;> ring
  have h : ‖arg‖ = 1 := by
    unfold arg
    simp only [norm_div, norm_mul, vi, vj, vij]
    apply (div_eq_iff (mul_ne_zero (mul_ne_zero (norm_ne_zero_iff.mpr hi)
      (norm_ne_zero_iff.mpr hj)) (norm_ne_zero_iff.mpr hij))).mpr
    ring
  refine ⟨e, by rw [e]; exact h, ?_, by rw [e]⟩
  rw [e]
  exact norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)
end Q484.Height
