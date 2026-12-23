import Mathlib

namespace Q484.PackSeven

variable {α E V : Type*} [AddCommGroup E] [Module ℝ E]

/-- N6CreationJet 的 annihilation、rel 可分别取两侧为 u、v，
由真实框架 F 在 Ω 上的局部等式和坐标联合分离性推出。 -/
theorem n6FrameEqOfLocalEq (F : α → E →ₗ[ℝ] (V → ℂ)) (Ω : α → Set V)
    (sep : ∀ u, (∀ k x, x ∈ Ω k → F k u x = 0) → u = 0)
    {u v : E} (h : ∀ k x, x ∈ Ω k → F k u x = F k v x) : u = v := by
  apply sub_eq_zero.mp
  apply sep
  intro k x hx
  rw [map_sub, Pi.sub_apply, h k x hx, sub_self]

/-- N6Kodaira 在 N6CreationJet 的 adj 分部积分前用本式分解测试截面。
父卡须落实实际图域 Ω、坐标 F 及联合分离性 sep、截断算子 L 与分割 χ，
证明乘法公式和逐点分割。局部分部积分、截断导数项抵消及
annihilation、rel 的局部计算仍待几何输入。 -/
theorem n6FrameLocalizationIdentity [Fintype α]
    (F : α → E →ₗ[ℝ] (V → ℂ)) (Ω : α → Set V)
    (sep : ∀ u, (∀ k x, x ∈ Ω k → F k u x = 0) → u = 0)
    (L : α → E →ₗ[ℝ] E) (χ : α → α → V → ℝ)
    (act : ∀ k l u x, x ∈ Ω k → F k (L l u) x = (χ k l x : ℂ) * F k u x)
    (part : ∀ k x, x ∈ Ω k → ∑ l, χ k l x = 1) :
    ∀ u, ∑ l, L l u = u := by
  intro u
  apply n6FrameEqOfLocalEq F Ω sep
  intro k x hx
  rw [map_sum, Finset.sum_apply]
  calc
    _ = ∑ l, (χ k l x : ℂ) * F k u x :=
      Finset.sum_congr rfl fun l _ => act k l u x hx
    _ = F k u x := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, part k x hx, Complex.ofReal_one, one_mul]

#print axioms n6FrameEqOfLocalEq
#print axioms n6FrameLocalizationIdentity
end Q484.PackSeven
