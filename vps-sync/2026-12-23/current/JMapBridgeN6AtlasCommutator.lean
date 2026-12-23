import JMapBridgeN6FrameCommutatorTransfer
import JMapBridgeN6FrameHessianScale
import JMapBridgeN6FrameLocalizationIdentity
import JMapBridgeN6FrameCurvatureScale

namespace Q484.PackSeven
open Filter Topology Q484.Projection
open scoped ContDiff

/- N6Kodaira 在 n6CreationJet 的 rel、dom 位置使用下面的两项结论，取曲率矩阵 H。
   实际标架提供联合分离性、光滑性和一阶坐标公式，单位势提供共同的 G 和列界。
   张量幂的 Hessian 由此推出。全局伴随和种子湮灭仍须另证。 -/
theorem n6AtlasCommutator {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {α I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℝ E]
    (D A : I → E →ₗ[ℝ] E) (F : α → E →ₗ[ℝ] (V → ℂ)) (Ω : α → Set V)
    (sep : ∀ u, (∀ k x, x ∈ Ω k → F k u x = 0) → u = 0)
    (a : α → V → ℝ) (M : ℕ) (w : α → I → V) (G : I → I → ℝ) (K₀ : ℝ)
    (ha : ∀ k x, x ∈ Ω k → 0 < a k x)
    (hs : ∀ k x, x ∈ Ω k → ContDiffAt ℝ 2 (a k) x)
    (hu : ∀ k u x, x ∈ Ω k → ContDiffAt ℝ 2 (F k u) x)
    (hD : ∀ k j u x, x ∈ Ω k →
      F k (D j u) =ᶠ[𝓝 x] (fun y => n6Dbar (F k u) y (w k j)))
    (hA : ∀ k i u x, x ∈ Ω k → F k (A i u) =ᶠ[𝓝 x]
      n6BKAdj (n6FramePotential (fun y => a k y ^ M)) (w k i) (F k u))
    (unitHess : ∀ k j i x, x ∈ Ω k →
      n6BKHess (n6FramePotential (a k)) x (w k j) (w k i) = (G j i : ℂ))
    (columns : ∀ i, K₀ + ∑ j ∈ Finset.univ.erase i, |G j i| ≤ G i i) :
    let H := fun j i => (M : ℝ) * G j i
    (∀ j i (u : E), D j (A i u) = A i (D j u) + H j i • u) ∧
    (∀ i, K₀ * (M : ℝ) + ∑ j ∈ Finset.univ.erase i, |H j i| ≤ H i i) := by
  intro H
  refine ⟨?_, n6FrameCurvatureScale G K₀ columns M⟩
  have scaled (k j i x) (hx : x ∈ Ω k) :
      n6BKHess (n6FramePotential (fun y => a k y ^ M)) x (w k j) (w k i) =
        (H j i : ℂ) := by
    rw [n6FrameHessianScale (a k) x (ha k x hx) (hs k x hx) M,
      unitHess k j i x hx]
    simp only [H, Complex.ofReal_mul, Complex.ofReal_natCast]
  intro j i u
  apply n6FrameEqOfLocalEq F Ω sep
  intro k x hx
  exact n6FrameCommutatorTransfer D A (F k) (Ω k) (a k) M (w k) H
    (ha k) (hs k) (hu k) (hD k) (hA k) (scaled k) j i u x hx

#print axioms n6AtlasCommutator
end Q484.PackSeven
