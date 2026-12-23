import JMapBridgeN6FiniteSectionSpan
import JMapBridgeN6LpEnergyRepresentative

open MeasureTheory Filter
namespace Q484.PackSeven

variable {X U : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] (J : U →ₗᵢ[ℝ] Lp ℂ 2 μ)

theorem n6LpZeroRep : n6LpRep J 0 0 := by
  refine ⟨MemLp.zero, ?_⟩
  rw [map_zero]
  exact (Lp.coeFn_zero ℂ 2 μ).symm

theorem n6LpAddRep (u v : U) (f g : X → ℂ)
    (hf : n6LpRep J u f) (hg : n6LpRep J v g) :
    n6LpRep J (u + v) (f + g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [map_add]
  filter_upwards [hf.2, hg.2, Lp.coeFn_add (J u) (J v)] with x hx hy hs
  exact (congrArg₂ (fun a b : ℂ => a + b) hx hy).trans hs.symm

theorem n6LpSmulRep (a : ℝ) (u : U) (f : X → ℂ)
    (hf : n6LpRep J u f) : n6LpRep J (a • u) (a • f) := by
  refine ⟨hf.1.const_smul a, ?_⟩
  rw [map_smul]
  filter_upwards [hf.2, Lp.coeFn_smul a (J u)] with x hx hs
  exact (congrArg (fun z : ℂ => a • z) hx).trans hs.symm

/- N6Kodaira 第 854 行，在 n6CoreGeometricOperator 的 algebraize 调用处
用 n6LpSectionSpan 的末项。原几何构造须提供平凡化、测度 μ、等距嵌入 J、
实际截面空间 Sec 与线性求值 value、有限族 σ 及其像 s，证明 basisRep，
并用正则性或投影证明图核向量属于该 span 的闭包。 -/
theorem n6LpSectionSpan {Sec : Type*} [AddCommGroup Sec] [Module ℝ Sec] {m : ℕ}
    (σ : Fin m → Sec) (s : Fin m → U) (value : Sec →ₗ[ℝ] (X → ℂ))
    (basisRep : ∀ i, n6LpRep J (s i) (value (σ i))) :
    let L := Submodule.span ℝ (Set.range s)
    IsClosed (L : Set U) ∧
    (∀ u ∈ L, ∃ c : Fin m → ℝ,
      (∑ i, c i • s i) = u ∧
      value (∑ i, c i • σ i) = ∑ i, c i • value (σ i) ∧
      n6LpRep J u (value (∑ i, c i • σ i))) ∧
    (∀ u ∈ L, ∃ sec : Sec, n6LpRep J u (value sec)) ∧
    ∀ u ∈ closure (L : Set U), ∃ sec : Sec, n6LpRep J u (value sec) :=
  n6FiniteSectionSpan σ s value (n6LpRep J) (n6LpZeroRep J)
    (n6LpAddRep J) (n6LpSmulRep J) basisRep

#print axioms n6LpZeroRep
#print axioms n6LpAddRep
#print axioms n6LpSmulRep
#print axioms n6LpSectionSpan
end Q484.PackSeven
