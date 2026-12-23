import JMapBridgeN6CoreTripleNorm
import JMapBridgeN6CoreGeometricOperator

namespace Q484.Projection
open Filter Topology
open scoped InnerProductSpace

/- N6Kodaira, TeX 842–881. At the algebraize input of n6CoreGeometricOperator
   use its actual Dc, Ac, ιH, ιU and core adjoint identity. Supply u from
   graph approximation of (x,0), and take L to be the embedded real section
   space. Its closedness and density of the adjoint span in Lᗮ must still
   come from the geometric construction, as must the section representative. -/
theorem n6WeakKernelLimit {I E H U : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (D A : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H)
    (ιU : E →ₗᵢ[ℝ] U)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ)
    (u : ℕ → E) (x : U)
    (hx : Tendsto (fun n => ιU (u n)) atTop (𝓝 x))
    (hD : Tendsto (fun n => n6CoreForm ιH (fun i => D i (u n))) atTop (𝓝 0)) :
    (∀ i v, ⟪x, ιU (A i v)⟫_ℝ = 0) ∧
    ∀ L : Submodule ℝ U, IsClosed (L : Set U) →
      (Lᗮ : Set U) ⊆ closure ((Submodule.span ℝ
        (Set.range fun p : I × E => ιU (A p.1 p.2))) : Set U) → x ∈ L := by
  have orth (i : I) (v : E) : ⟪x, ιU (A i v)⟫_ℝ = 0 := by
    have comp : Tendsto (fun n => D i (u n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) (show Tendsto
        (fun n => ‖n6CoreForm ιH (fun j => D j (u n))‖) atTop (𝓝 0) from
          by simpa only [norm_zero] using hD.norm)
      unfold n6CoreForm
      rw [ιH.norm_map]
      exact PiLp.norm_apply_le (WithLp.toLp 2 (fun j => D j (u n)) :
        PiLp 2 (fun _ : I => E)) i
    have h₁ : Tendsto (fun n => ⟪ιU (u n), ιU (A i v)⟫_ℝ) atTop
        (𝓝 ⟪x, ιU (A i v)⟫_ℝ) := hx.inner tendsto_const_nhds
    have h₂ : Tendsto (fun n => ⟪D i (u n), v⟫_ℝ) atTop
        (𝓝 ⟪(0 : E), v⟫_ℝ) := comp.inner tendsto_const_nhds
    simp only [ιU.inner_map_map] at h₁
    simp only [adj, inner_zero_left] at h₂
    exact tendsto_nhds_unique h₁ h₂
  refine ⟨orth, ?_⟩
  intro L hL hdense
  let f : U →L[ℝ] ℝ := innerSL ℝ x
  have hspan : Submodule.span ℝ (Set.range fun p : I × E => ιU (A p.1 p.2)) ≤
      f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,v⟩,rfl⟩
    exact orth i v
  have hmem : x ∈ Lᗮᗮ := by
    apply (Submodule.mem_orthogonal' (Lᗮ) x).mpr
    intro y hy
    have sub : ((Submodule.span ℝ (Set.range fun p : I × E => ιU (A p.1 p.2))) : Set U) ⊆
        (f.ker : Set U) := hspan
    exact closure_minimal sub f.isClosed_ker (hdense hy)
  rwa [L.orthogonal_orthogonal_eq_closure, hL.submodule_topologicalClosure_eq] at hmem

#print axioms n6WeakKernelLimit
end Q484.Projection
