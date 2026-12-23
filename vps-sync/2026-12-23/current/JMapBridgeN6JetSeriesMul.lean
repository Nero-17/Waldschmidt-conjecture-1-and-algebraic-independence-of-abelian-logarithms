import JMapBridgeN6JetSeriesProductExpansion
import JMapBridgeN6JetSeriesRegroup

namespace Q484.Arch

/-- N6Jet 在 TeX 868 处以 n6JetSeriesMul 构造 n6JetThreeBoundaryFromSeries
所需的原函数级数。父卡须在同一半径坐标下给出 f 的级数 ha 和
g = exp(z+y) 的级数 hb，辨认下列卷积系数与原乘积的多重指标系数，
并另行提供截面比较所需的其余级数和边界误差。 -/
theorem n6JetSeriesMul {d : ℕ} {rad : ℝ}
    {a b : (Fin d → ℕ) → ℂ} {f g : (Fin d → ℂ) → ℂ}
    (ha : N6JetRadiusSeries rad a f) (hb : N6JetRadiusSeries rad b g) :
    N6JetRadiusSeries rad
      (fun j => ∑' ij : (Fin d → ℕ) × (Fin d → ℕ),
        if ij.1 + ij.2 = j then a ij.1 * b ij.2 else 0)
      (fun x => f x * g x) := by
  obtain ⟨hrad, hvalue⟩ := n6JetSeriesProductExpansion ha hb
  exact n6JetSeriesRegroup
    (fun ij : (Fin d → ℕ) × (Fin d → ℕ) => ij.1 + ij.2)
    (fun ij => a ij.1 * b ij.2) rad (fun x => f x * g x) hrad hvalue

#print axioms n6JetSeriesMul
end Q484.Arch
