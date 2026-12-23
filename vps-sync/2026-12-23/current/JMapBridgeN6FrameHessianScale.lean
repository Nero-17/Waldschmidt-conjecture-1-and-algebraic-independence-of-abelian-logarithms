import JMapSevenN6BKLocalDifferential

namespace Q484.Projection

/- N6Kodaira 在 n6CreationJet 的 rel 调用位，以原局部标架模长代 a，
用正性和二阶光滑性消去 ha、hs，并以两条实际方向代 v、w。
本式给出混合曲率的张量幂系数，原标架的曲率识别、adj 和 annihilation
仍由几何构造提供。Real.log_pow 给出整个邻域上的势函数等式，含 M = 0。 -/
theorem n6FrameHessianScale {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (a : V → ℝ) (x : V) (_ha : 0 < a x) (_hs : ContDiffAt ℝ 2 a x)
    (M : ℕ) (v w : V) :
    n6BKHess (n6FramePotential (fun y => a y ^ M)) x v w =
      (M : ℂ) * n6BKHess (n6FramePotential a) x v w := by
  have hp : n6FramePotential (fun y => a y ^ M) = (M : ℝ) • n6FramePotential a := by
    funext y
    change -Real.log ((a y ^ M) ^ 2) = (M : ℝ) * (-Real.log (a y ^ 2))
    rw [← pow_mul, Nat.mul_comm M 2, pow_mul, Real.log_pow, mul_neg]
  have hh : fderiv ℝ (fderiv ℝ (n6FramePotential (fun y => a y ^ M))) =
      (M : ℝ) • fderiv ℝ (fderiv ℝ (n6FramePotential a)) := by
    rw [hp, fderiv_const_smul_field]
    exact fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ (n6FramePotential a)) (M : ℝ)
  have entry (p q : V) :
      (fderiv ℝ (fderiv ℝ (n6FramePotential (fun y => a y ^ M))) x p q : ℂ) =
      (M : ℂ) * (fderiv ℝ (fderiv ℝ (n6FramePotential a)) x p q : ℂ) := by
    rw [hh]
    change ((↑((M : ℝ) * fderiv ℝ (fderiv ℝ (n6FramePotential a)) x p q)) : ℂ) = _
    rw [Complex.ofReal_mul, Complex.ofReal_natCast]
  simp only [n6BKHess, entry]
  ring

#print axioms n6FrameHessianScale
end Q484.Projection
