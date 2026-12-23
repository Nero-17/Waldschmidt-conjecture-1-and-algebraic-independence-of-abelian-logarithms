import Mathlib

namespace Q484.PackSeven

/- N6Kodaira，TeX 842–881。在 n6WeakHarmonicJet 的 shifted 和 first
正则性论证中分别取 U = Uc，Z 为与所有移位测试向量
ιU v + ιU (∑ i, Ac i (Dc i v)) 正交的子空间、与所有一阶测试向量
ιU (Ac i v) 正交的子空间。两次调用可有不同的 m、采样 S、重建 R 和 q。
须从真实图表构造这些算子，并对各自弱核证明 hq 和 estimate，特别是
一阶弱核的定量采样界。此处只给出有限维性及维数界；还须证明弱解
有核心代表以落实 shifted、first，并由实际闭截面识别落实 sections。
原件回接时重验。 -/
theorem n6WeakKernelSampling {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] (Z : Submodule ℝ U)
    {m : ℕ} (S : U →ₗ[ℝ] (Fin m → ℝ)) (R : (Fin m → ℝ) →ₗ[ℝ] U)
    (q : ℝ) (hq : q < 1) (estimate : ∀ z ∈ Z, ‖z - R (S z)‖ ≤ q * ‖z‖) :
    Set.InjOn S (Z : Set U) ∧ Function.Injective (S.comp Z.subtype) ∧
      FiniteDimensional ℝ Z ∧ Module.finrank ℝ Z ≤ m := by
  have onZ : Set.InjOn S (Z : Set U) := by
    intro x hx y hy hxy
    by_contra ne
    have h := estimate (x - y) (Z.sub_mem hx hy)
    rw [map_sub, hxy, sub_self, map_zero, sub_zero] at h
    have strict := mul_lt_mul_of_pos_right hq (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
    rw [one_mul] at strict
    exact (not_lt_of_ge h) strict
  have inj : Function.Injective (S.comp Z.subtype) := by
    intro x y h
    exact Subtype.ext (onZ x.property y.property h)
  refine ⟨onZ, inj, FiniteDimensional.of_injective (S.comp Z.subtype) inj, ?_⟩
  simpa only [Module.finrank_pi, Fintype.card_fin] using
    (LinearMap.finrank_le_finrank_of_injective inj)

#print axioms n6WeakKernelSampling
end Q484.PackSeven
