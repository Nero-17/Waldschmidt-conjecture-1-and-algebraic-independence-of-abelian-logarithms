import Mathlib

namespace Q484.PackSeven
open Module
open scoped InnerProductSpace

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/- N6Kodaira 在 N6WeakHarmonicJet 的 shifted 与 first 两处分别取 Z 为
移位测试族与一阶伴随测试族的张成空间的正交补。两次均须从原链取得
有限维性及秩上界 hdim，并由实际截面像证明 hb 与 hZ，允许空族。
下方 n6WeakKernelCoreLift 在 b 来自核心时给出这两个调用位的测试等式。
sections 的实际代数截面与代表关系仍须另证。 -/
theorem n6WeakKernelExhaustion (Z : Submodule ℝ U) [FiniteDimensional ℝ Z]
    (m : ℕ) (hdim : finrank ℝ Z ≤ m) (b : Fin m → U)
    (hb : LinearIndependent ℝ b) (hZ : ∀ i, b i ∈ Z) :
    Z = Submodule.span ℝ (Set.range b) ∧
      ∀ x ∈ Z, ∃ c : Fin m → ℝ, ∑ i, c i • b i = x := by
  have sub : Submodule.span ℝ (Set.range b) ≤ Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hZ i
  have eq : Submodule.span ℝ (Set.range b) = Z := by
    apply Submodule.eq_of_le_of_finrank_le sub
    rw [finrank_span_eq_card hb, Fintype.card_fin]
    exact hdim
  refine ⟨eq.symm, ?_⟩
  intro x hx
  apply (Submodule.mem_span_range_iff_exists_fun ℝ).mp
  rw [eq]
  exact hx

theorem n6WeakKernelCoreLift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ιU : E →ₗᵢ[ℝ] U) (Z : Submodule ℝ U) [FiniteDimensional ℝ Z]
    (m : ℕ) (hdim : finrank ℝ Z ≤ m) (w : Fin m → E)
    (hb : LinearIndependent ℝ (fun i => ιU (w i))) (hZ : ∀ i, ιU (w i) ∈ Z) :
    ∀ x ∈ Z, ∃ u : E, ∀ v : E, ⟪x, ιU v⟫_ℝ = ⟪ιU u, ιU v⟫_ℝ := by
  intro x hx
  obtain ⟨c,hc⟩ := (n6WeakKernelExhaustion Z m hdim (fun i => ιU (w i)) hb hZ).2 x hx
  refine ⟨∑ i, c i • w i, ?_⟩
  intro v
  simp only [map_sum, map_smul, hc]

#print axioms n6WeakKernelExhaustion
#print axioms n6WeakKernelCoreLift
end Q484.PackSeven
