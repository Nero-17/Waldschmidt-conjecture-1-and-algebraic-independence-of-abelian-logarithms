import JMapSevenN6BKLocalDifferential

namespace Q484.Projection
open Complex

/- N6Kodaira 在 AtlasCommutator 的单位势混合项处调用。
以实际局部标架模长和图上方向代入 a、v、w，验证 ha、hs。
右端四个方向的 Levi 值仍须由实际标架曲率计算给出。 -/
theorem n6FrameLeviPolar {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (a : V → ℝ) (x : V) (ha : 0 < a x) (hs : ContDiffAt ℝ 2 a x)
    (v w : V) :
    let L := n6FrameLevi a x
    n6BKHess (n6FramePotential a) x v w =
      ((L (v + w) - L v - L w : ℝ) : ℂ) / 2 +
      I * ((L (I • v + w) - L v - L w : ℝ) : ℂ) / 2 := by
  have smooth : ContDiffAt ℝ 2 (n6FramePotential a) x := by
    unfold n6FramePotential
    exact ((hs.pow 2).log (pow_ne_zero 2 ha.ne')).neg
  have symm := smooth.isSymmSndFDerivAt (by simp)
  have ii : I • (I • v) = -v := by rw [smul_smul, I_mul_I, neg_one_smul]
  intro L
  simp only [L, n6FrameLevi, n6BKHess, smul_add, ii, map_add, map_neg,
    _root_.add_apply, _root_.neg_apply, neg_neg]
  rw [symm w v, symm (I • w) (I • v), symm w (I • v), symm (I • w) v]
  push_cast
  ring

end Q484.Projection
