import JMapBridgeN6RadiusSeriesUnique
import JMapBridgeN6JetConvolutionFinite
import JMapBridgeN6JetMatrixFiniteProduct

namespace Q484.Arch
open Q484.Smooth
set_option maxHeartbeats 1800000

/- N6Jet 在 TeX 868 的原函数 jet 算子识别处调用 n6ProductJetIdentification。
   在同一原图取 f 为局部函数，g 为 exp(z+y)，h 为实际乘积函数。
   以两因子及实际 jet 的同半径展开给出 a,b,c 和 ha,hb,hc，
   用管内正半径与单位环面上的乘积公式消去 hr、same。
   最后将原截断阶代入 J，替换原算子估计中的乘积矩阵。 -/
theorem n6ProductJetIdentification {d : ℕ} {rad : ℝ} (hr : 0 < rad)
    {a b c : (Fin d → ℕ) → ℂ} {f g h : (Fin d → ℂ) → ℂ}
    (ha : N6JetRadiusSeries rad a f) (hb : N6JetRadiusSeries rad b g)
    (hc : N6JetRadiusSeries rad c h)
    (same : ∀ x : Fin d → ℂ, (∀ i, ‖x i‖ = 1) → h x = f x * g x) :
    c = (fun k => ∑ i ∈ Finset.Iic k, a i * b (k - i)) ∧
    ∀ J : ℕ, jetMulMatrix (jetIndices d J) c =
      jetMulMatrix (jetIndices d J) a * jetMulMatrix (jetIndices d J) b := by
  have prod : N6JetRadiusSeries rad
      (fun k => ∑ i ∈ Finset.Iic k, a i * b (k - i)) (fun x => f x * g x) := by
    rw [← funext (n6JetConvolutionFinite a b)]
    exact n6JetSeriesMul ha hb
  obtain ⟨coeff,mat⟩ := n6RadiusSeriesUnique hr hc prod same
  refine ⟨coeff,fun J => (mat (jetIndices d J)).trans ?_⟩
  symm
  refine n6JetMatrixFiniteProduct _ ?_ a b
  intro i hi l hl
  exact (mem_jetIndices d J l).mpr
    (lt_of_le_of_lt (Finset.sum_le_sum (fun x _ => hl x)) ((mem_jetIndices d J i).mp hi))

#print axioms n6ProductJetIdentification
end Q484.Arch
