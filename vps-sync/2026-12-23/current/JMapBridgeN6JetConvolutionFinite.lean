import JMapBridgeN6JetSeriesMul
import Mathlib.Data.Pi.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.UpperLower.Basic

namespace Q484.Arch

/- N6Jet，TeX 842–881 的乘积 jet 提取处。用原图同一坐标和半径下
f 与向量、加性指数因子 g 的系数替换 a,b。n6JetSeriesMulFinite 的
ha,hb 仍须分别由这两个因子的实际展开给出。将所得乘积级数交给
n6JetThreeBoundaryFromSeries 的原函数项。原截断集代入 S，次数降闭
给出 lower，保留的第 k 项用 hk 和 n6JetConvolutionFiniteOn 识别。
截面比较和边界误差另由父项提供，原件回接时重验。 -/
theorem n6JetConvolutionFinite {d : ℕ} (a b : (Fin d → ℕ) → ℂ) (k : Fin d → ℕ) :
    (∑' ij : (Fin d → ℕ) × (Fin d → ℕ),
      if ij.1 + ij.2 = k then a ij.1 * b ij.2 else 0) =
      ∑ i ∈ Finset.Iic k, a i * b (k - i) := by
  let graph := fun i : Fin d → ℕ => (i, k - i)
  have inj : Function.Injective graph := fun _ _ h => congrArg Prod.fst h
  rw [tsum_eq_sum (s := (Finset.Iic k).image graph)]
  · rw [Finset.sum_image inj.injOn]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have he : i + (k - i) = k := by
      funext t
      exact Nat.add_sub_of_le (Finset.mem_Iic.mp hi t)
    exact if_pos he
  · rintro ⟨i,j⟩ hout
    apply if_neg
    intro h
    change i + j = k at h
    have hi : i ≤ k := by
      rw [← h]
      exact fun t => Nat.le_add_right (i t) (j t)
    have hj : k - i = j := by
      rw [← h]
      funext t
      exact Nat.add_sub_cancel_left (i t) (j t)
    exact hout (Finset.mem_image.mpr ⟨i, Finset.mem_Iic.mpr hi, Prod.ext rfl hj⟩)

theorem n6JetConvolutionFiniteOn {d : ℕ} (a b : (Fin d → ℕ) → ℂ)
    (S : Finset (Fin d → ℕ)) (lower : IsLowerSet (S : Set (Fin d → ℕ)))
    (k : Fin d → ℕ) (hk : k ∈ S) :
    (∑' ij : (Fin d → ℕ) × (Fin d → ℕ),
      if ij.1 + ij.2 = k then a ij.1 * b ij.2 else 0) =
      ∑ i ∈ S.filter (fun i => i ≤ k), a i * b (k - i) := by
  have cut : S.filter (fun i => i ≤ k) = Finset.Iic k := by
    ext i
    rw [Finset.mem_filter, Finset.mem_Iic]
    exact ⟨And.right, fun hi => ⟨lower hi hk, hi⟩⟩
  rw [cut]
  exact n6JetConvolutionFinite a b k

theorem n6JetSeriesMulFinite {d : ℕ} {rad : ℝ}
    {a b : (Fin d → ℕ) → ℂ} {f g : (Fin d → ℂ) → ℂ}
    (ha : N6JetRadiusSeries rad a f) (hb : N6JetRadiusSeries rad b g) :
    N6JetRadiusSeries rad (fun k => ∑ i ∈ Finset.Iic k, a i * b (k - i))
      (fun x => f x * g x) := by
  have he := funext (n6JetConvolutionFinite a b)
  rw [← he]
  exact n6JetSeriesMul ha hb

#print axioms n6JetConvolutionFinite
#print axioms n6JetConvolutionFiniteOn
#print axioms n6JetSeriesMulFinite
end Q484.Arch
