import JMapBridgeN6WeakHarmonicJet

namespace Q484.PackSeven
open scoped InnerProductSpace

/- N6Kodaira, TeX 854. At the call to n6ResolventHarmonicLift in
   n6WeakHarmonicJet instantiate D,A,ιU,adj,denseU with Dc,Ac and the
   actual dense core embedding and adjoint formula. Use the first
   equivalence to read the tests in first as membership in Z and the
   second to pass a core representative in Z to sections. Regularity
   for shifted and first and the geometric section identification
   still have to be proved on the original model. -/
theorem n6ClosedCoreWeakSpan {I E U : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (D A : I → E →ₗ[ℝ] E) (ιU : E →ₗᵢ[ℝ] U)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ)
    (denseU : DenseRange ιU) :
    let Z := (Submodule.span ℝ (Set.range fun p : I × E => ιU (A p.1 p.2)))ᗮ
    (∀ x : U, x ∈ Z ↔ ∀ i v, ⟪x, ιU (A i v)⟫_ℝ = 0) ∧
    (∀ u : E, ιU u ∈ Z ↔ ∀ i, D i u = 0) := by
  intro Z
  let S := Set.range fun p : I × E => ιU (A p.1 p.2)
  have tests (x : U) : x ∈ Z ↔ ∀ i v, ⟪x, ιU (A i v)⟫_ℝ = 0 := by
    change x ∈ (Submodule.span ℝ S)ᗮ ↔ _
    rw [Submodule.mem_orthogonal']
    constructor
    · intro h i v
      exact h _ (Submodule.subset_span (show ιU (A i v) ∈ S from ⟨(i,v),rfl⟩))
    · intro h y hy
      induction hy using Submodule.span_induction with
      | mem y hmem =>
        obtain ⟨⟨i,v⟩,rfl⟩ := hmem
        exact h i v
      | zero => exact inner_zero_right _
      | add y z _ _ hy hz => rw [inner_add_right,hy,hz,add_zero]
      | smul c y _ hy => rw [inner_smul_right,hy,mul_zero]
  refine ⟨tests, fun u => ?_⟩
  rw [tests]
  constructor
  · intro h i
    have hz := h i (D i u)
    rw [ιU.inner_map_map, ← adj i u (D i u)] at hz
    exact inner_self_eq_zero.mp hz
  · intro h i v
    rw [ιU.inner_map_map, ← adj i u v, h i, inner_zero_left]

#print axioms n6ClosedCoreWeakSpan
end Q484.PackSeven
