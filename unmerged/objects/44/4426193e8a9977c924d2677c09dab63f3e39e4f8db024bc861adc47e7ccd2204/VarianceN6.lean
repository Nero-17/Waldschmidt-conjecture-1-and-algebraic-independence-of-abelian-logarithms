import Q484.Spectral.ImageTarget

namespace Q484.Unnumbered
open Q484.Tensor Q484.Spectral

private theorem scalarVarianceN6 {I : Type} [Fintype I] (f : I → ℝ)
    (a : ℝ) (p : I → ℝ) (hp : ∑ i, p i = 1) :
    ∑ i, p i * (∑ j, p j * (f i - f j)^2) ≤
      2 * ∑ i, p i * (a - f i)^2 := by
  have expand (b : ℝ) :
      ∑ j, p j * (b - f j)^2 =
      (a - b)^2 + (∑ j, p j * (a - f j)^2) -
        2 * (a - b) * (∑ j, p j * (a - f j)) := by
    calc
      _ = ∑ j, (p j * (a - b)^2 + p j * (a - f j)^2 -
          2 * (a - b) * (p j * (a - f j))) := by
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, hp, one_mul, ← Finset.mul_sum]
  have distribute (i : I) :
      p i * (∑ j, p j * (f i - f j)^2) =
      p i * (a - f i)^2 + p i * (∑ j, p j * (a - f j)^2) -
        p i * (2 * (a - f i) * (∑ j, p j * (a - f j))) := by
    rw [expand (f i), mul_sub, mul_add]
  simp_rw [distribute]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul]
  have cross (i : I) : p i * (2 * (a - f i) * (∑ j, p j * (a - f j))) =
      2 * (∑ j, p j * (a - f j)) * (p i * (a - f i)) := by ring
  simp_rw [cross]
  rw [← Finset.mul_sum]
  nlinarith [sq_nonneg (∑ j, p j * (a - f j))]

theorem varianceN6 {I : Type} [Fintype I] (x : I → ℝ × ℝ) (z : ℝ × ℝ)
    (p : I → ℝ) (hp : ∑ i, p i = 1) :
    ∑ i, p i * (∑ j, p j * cartesianLength (x i) (x j) ^ 2) ≤
      2 * ∑ i, p i * cartesianLength z (x i) ^ 2 := by
  have length_sq (u v : ℝ × ℝ) :
      cartesianLength u v ^ 2 = (u.1 - v.1)^2 + (u.2 - v.2)^2 :=
    Real.sq_sqrt (by positivity)
  simp_rw [length_sq, mul_add, Finset.sum_add_distrib]
  rw [mul_add]
  exact add_le_add (scalarVarianceN6 (fun i => (x i).1) z.1 p hp)
    (scalarVarianceN6 (fun i => (x i).2) z.2 p hp)

end Q484.Unnumbered
