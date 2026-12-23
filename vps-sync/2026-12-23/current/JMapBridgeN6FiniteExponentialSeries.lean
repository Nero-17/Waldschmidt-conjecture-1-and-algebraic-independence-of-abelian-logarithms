import JMapBridgeN6ExponentialWordSum
import JMapBridgeN6ExponentialLayerSum
import JMapBridgeN6JetSeriesRegroup

namespace Q484.Arch
open scoped Classical

/- N6Jet 842–881：原图表 z+y 的指数项在公共半径 rad 处调用
n6FiniteExponentialSeries。以实际有限单项式的标签、指数和系数消去
I、p、c，仍须识别原图表上的函数及合并系数，再与其余因子相乘，
接 n6JetThreeBoundaryFromSeries 的 ha。 -/
set_option maxHeartbeats 2400000 in
theorem n6FiniteExponentialSeries {I : Type} [Fintype I] {d : ℕ}
    (p : I → Fin d → ℕ) (c : I → ℂ) (rad : ℝ) :
    let u := fun x : Fin d → ℂ => ∑ a, c a * ∏ i, ((rad : ℂ) * x i) ^ p a i
    ∃ a, N6JetRadiusSeries rad a (fun x => Complex.exp (u x)) := by
  intro u
  let W := fun k : ℕ => Fin k → I
  let deg := fun (k : ℕ) (w : Fin k → I) => ∑ t, p (w t)
  let coeff := fun (k : ℕ) (w : Fin k → I) => ∏ t, c (w t)
  let term := fun k (w : Fin k → I) => coeff k w * (rad : ℂ) ^ (∑ i, deg k w i)
  let A := fun (x : Fin d → ℂ) k (w : Fin k → I) =>
    term k w * ∏ i, x i ^ deg k w i
  let B := fun k (w : Fin k → I) => ‖term k w‖
  let R := ∑ a, ‖c a * (rad : ℂ) ^ (∑ i, p a i)‖
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB : ∀ k, ∑ w, B k w = R ^ k :=
    fun k => (n6ExponentialWordSum p c rad (fun _ => 1) k).2
  have layers (x : Fin d → ℂ) (hx : ∀ i, ‖x i‖ = 1) :
      Summable (fun s : Sigma W => B s.1 s.2 / (s.1.factorial : ℝ)) ∧
      HasSum (fun s : Sigma W => A x s.1 s.2 / (s.1.factorial : ℂ)) (Complex.exp (u x)) := by
    have hA : ∀ k, ∑ w, A x k w = u x ^ k := by
      intro k
      have hu : u x = ∑ a, c a * (rad : ℂ) ^ (∑ i, p a i) * ∏ i, x i ^ p a i := by
        simp only [u, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]
      rw [hu]
      exact (n6ExponentialWordSum p c rad x k).1
    have hAB : ∀ k w, ‖A x k w‖ ≤ B k w := by
      intro k w
      simp [A, B, norm_mul, norm_prod, norm_pow, hx]
    have h := Q484.Readout.n6ExponentialLayerSum W (A x) B (u x) R hR hA hB hAB
    exact ⟨h.1, h.2.2⟩
  let P := fun s : Sigma W => deg s.1 s.2
  let C := fun s : Sigma W => coeff s.1 s.2 / (s.1.factorial : ℂ)
  refine ⟨_, n6JetSeriesRegroup P C rad (fun x => Complex.exp (u x)) ?_ ?_⟩
  · refine (layers (fun _ => 1) (fun _ => norm_one)).1.congr ?_
    intro s
    simp only [C, P, B, term, div_mul_eq_mul_div, norm_div, Complex.norm_natCast]
  · intro x hx
    refine (layers x hx).2.congr_fun ?_
    intro s
    simp only [C, P, A, term, div_mul_eq_mul_div]

#print axioms n6FiniteExponentialSeries
end Q484.Arch
