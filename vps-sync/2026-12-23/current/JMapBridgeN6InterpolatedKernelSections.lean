import JMapBridgeN6SampleMatrixInterpolation
import JMapBridgeN6ClosedCoreWeakSpan
import JMapBridgeN6LpSectionSpan

namespace Q484.PackSeven
open MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 2000000

/- N6Kodaira，TeX 854。将 n6InterpolatedKernelSections 的两个结论代入
n6WeakHarmonicJet 的 first 和 sections。父卡须给出真实核心 D、A、ιU、
伴随与稠密性，同一 Jlp、value 下闭向量 w 与截面 σ 的对应，以及同一
取样 S 在弱核上的单射和实际取样子式的可逆性。移位方程另需正则性。 -/
theorem n6InterpolatedKernelSections {I E U X Sec : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [MeasurableSpace X] [AddCommGroup Sec] [Module ℝ Sec]
    (D A : I → E →ₗ[ℝ] E) (ιU : E →ₗᵢ[ℝ] U)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ)
    (denseU : DenseRange ιU)
    (μ : Measure X) (Jlp : U →ₗᵢ[ℝ] Lp ℂ 2 μ) (value : Sec →ₗ[ℝ] (X → ℂ))
    {m : ℕ} (w : Fin m → E) (σ : Fin m → Sec)
    (closed : ∀ j i, D j (w i) = 0)
    (basisRep : ∀ i, n6LpRep Jlp (ιU (w i)) (value (σ i)))
    (S : U →ₗ[ℝ] (Fin m → ℝ))
    (inj : Set.InjOn S (↑((Submodule.span ℝ
      (Set.range fun p : I × E => ιU (A p.1 p.2)))ᗮ) : Set U))
    (det : IsUnit (Matrix.of (fun i j : Fin m => S (ιU (w j)) i)).det) :
    (∀ x : U, (∀ i v, ⟪x, ιU (A i v)⟫_ℝ = 0) →
      ∃ u : E, ∀ v : E, ⟪x, ιU v⟫_ℝ = ⟪ιU u, ιU v⟫_ℝ) ∧
    (∀ u : E, (∀ i, D i u = 0) → ∃ sec : Sec, n6LpRep Jlp (ιU u) (value sec)) := by
  let Z := (Submodule.span ℝ (Set.range fun p : I × E => ιU (A p.1 p.2)))ᗮ
  let b := fun i => ιU (w i)
  have weak := n6ClosedCoreWeakSpan D A ιU adj denseU
  obtain ⟨C,interp,_⟩ := n6SampleMatrixInterpolation S b det
  have hb : ∀ i, b i ∈ Z := fun i => (weak.2 (w i)).mpr (fun j => closed j i)
  have coords (x : U) (hx : x ∈ Z) : (∑ i, C (S x) i • b i) = x := by
    have mem : (∑ i, C (S x) i • b i) ∈ Z :=
      Z.sum_mem (fun i _ => Z.smul_mem _ (hb i))
    exact inj mem hx (interp (S x))
  constructor
  · intro x hx
    refine ⟨∑ i, C (S x) i • w i, fun v => ?_⟩
    have lift : ιU (∑ i, C (S x) i • w i) = x := by
      simpa only [map_sum, map_smul, b] using coords x ((weak.1 x).mpr hx)
    rw [lift]
  · intro u hu
    apply (n6LpSectionSpan Jlp σ b value basisRep).2.2.1 (ιU u)
    rw [← coords (ιU u) ((weak.2 u).mpr hu)]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i)))

#print axioms n6InterpolatedKernelSections
end Q484.PackSeven
