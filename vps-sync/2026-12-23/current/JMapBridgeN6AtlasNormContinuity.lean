import Mathlib

namespace Q484.PackSeven

/- N6Kodaira，TeX 842–881。代表几乎处处为零推逐点为零时，先对 S u
取范数，用第一项的连续性及真实体积在非空开集上的正性。第二项代入
n6AtlasGlobalAdjoint 的 nz。原图册须给出 U 的开覆盖、Ω、e、maps、ce；
实际标架读数 S、r、F 和度量 a 的 M 次幂须验证 frame、hr、ha、cF
以及图内正权 pos。无需选择全局连续相位。原件回接后重验。 -/
theorem n6AtlasNormContinuity {E X α : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace X]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (F : α → E →ₗ[ℝ] (V → ℂ)) (Ω : α → Set V) (U : α → Set X)
    (e : α → X → V) (S : E → X → ℂ) (r : α → X → ℂ)
    (M : ℕ) (a : α → V → ℝ)
    (cover : ∀ x, ∃ k, x ∈ U k) (hU : ∀ k, IsOpen (U k))
    (maps : ∀ k x, x ∈ U k → e k x ∈ Ω k)
    (ce : ∀ k, ContinuousOn (e k) (U k))
    (frame : ∀ k u x, x ∈ U k → S u x = r k x * F k u (e k x))
    (hr : ∀ k x, x ∈ U k → ‖r k x‖ = a k (e k x) ^ M)
    (ha : ∀ k, ContinuousOn (a k) (Ω k))
    (cF : ∀ k u, ContinuousOn (F k u) (Ω k)) :
    (∀ u, Continuous (fun x => ‖S u x‖)) ∧
    ((∀ k y, y ∈ Ω k → 0 < a k y) → ∀ k x, x ∈ U k → r k x ≠ 0) := by
  constructor
  · intro u
    refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨k, hx⟩ := cover x
    have into : Set.MapsTo (e k) (U k) (Ω k) := fun y hy => maps k y hy
    have localNorm : ContinuousOn (fun y => ‖S u y‖) (U k) := by
      refine ((((ha k).comp (ce k) into).pow M).mul
        ((cF k u).comp (ce k) into).norm).congr ?_
      intro y hy
      change ‖S u y‖ = a k (e k y) ^ M * ‖F k u (e k y)‖
      rw [frame k u y hy, norm_mul, hr k y hy]
    exact localNorm.continuousAt ((hU k).mem_nhds hx)
  · intro pos k x hx
    apply norm_pos_iff.mp
    rw [hr k x hx]
    exact pow_pos (pos k _ (maps k x hx)) M

#print axioms n6AtlasNormContinuity
end Q484.PackSeven
