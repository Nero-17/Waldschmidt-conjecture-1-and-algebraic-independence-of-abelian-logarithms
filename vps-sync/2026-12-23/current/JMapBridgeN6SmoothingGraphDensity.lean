import JMapBridgeN6CoreGraphClosure

namespace Q484.Projection
open Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 2000000

variable {I E H U W : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (D A : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H)
    (ιU : E →ₗᵢ[ℝ] U)
    (ιW : PiLp 2 (fun _ : I × I => E) →ₗᵢ[ℝ] W)

/- N6Kodaira, TeX 854. Use the second conclusion for the dense argument
   of n6CoreGeometricOperator and n6CoreGraphClosure. Instantiate E,D,A
   with the smooth core and the two geometric operators, and ιH,ιU,ιW
   with their actual completion maps. Supply R and B by smoothing forms
   and sections. Prove formLim and sectionLim by approximation, preserves
   by compatibility on closed core forms, cont separately at each scale,
   and defect by the weak-adjoint commutator estimate for this same pair.
   Those geometric constructions and estimates remain to be verified. -/
theorem n6SmoothingGraphDensity (R : ℕ → H → I → E) (B : ℕ → U → U)
    (formLim : ∀ y : H, Tendsto (fun n => n6CoreForm ιH (R n y)) atTop (𝓝 y))
    (sectionLim : ∀ z : U, Tendsto (fun n => B n z) atTop (𝓝 z))
    (preserves : ∀ n (v : I → E), n6CoreAlt D ιW v = 0 →
      n6CoreAlt D ιW (R n (n6CoreForm ιH v)) = 0)
    (cont : ∀ n, Continuous (fun y => n6CoreAlt D ιW (R n y)))
    (defect : ∀ y ∈ n6GraphK D ιH ιW, ∀ z : U,
      (∀ u : E, ⟪y,n6CoreForm ιH (fun i => D i u)⟫_ℝ = ⟪z,ιU u⟫_ℝ) →
      Tendsto (fun n => n6CoreAdj A ιU (R n y) - B n z) atTop (𝓝 0)) :
    (∀ y ∈ n6GraphK D ιH ιW, ∀ n, n6CoreAlt D ιW (R n y) = 0) ∧
    (∀ y ∈ n6GraphK D ιH ιW, ∀ z : U,
      (∀ u : E, ⟪y,n6CoreForm ιH (fun i => D i u)⟫_ℝ = ⟪z,ιU u⟫_ℝ) →
      (y,z,(0 : W)) ∈ closure (Set.range fun v : I → E =>
        (n6CoreForm ιH v,n6CoreAdj A ιU v,n6CoreAlt D ιW v))) := by
  have closedAlt : ∀ y ∈ n6GraphK D ιH ιW, ∀ n, n6CoreAlt D ιW (R n y) = 0 := by
    intro y hy n
    have closed : IsClosed {x : H | n6CoreAlt D ιW (R n x) = 0} :=
      isClosed_eq (cont n) continuous_const
    have sub : ((LinearMap.ker (n6GraphAltMap D ιW)).map (n6GraphFormMap ιH) : Set H) ⊆
        {x : H | n6CoreAlt D ιW (R n x) = 0} := by
      rintro _ ⟨v,hv,rfl⟩
      exact preserves n v hv
    exact closure_minimal sub closed hy
  refine ⟨closedAlt,?_⟩
  intro y hy z test
  have adjLim : Tendsto (fun n => n6CoreAdj A ιU (R n y)) atTop (𝓝 z) := by
    simpa only [sub_add_cancel, zero_add] using
      (defect y hy z test).add (sectionLim z)
  have altLim : Tendsto (fun n => n6CoreAlt D ιW (R n y)) atTop (𝓝 0) := by
    simp only [closedAlt y hy]
    exact tendsto_const_nhds
  refine mem_closure_of_tendsto ((formLim y).prodMk_nhds (adjLim.prodMk_nhds altLim)) ?_
  exact Eventually.of_forall fun n => ⟨R n y,rfl⟩

#print axioms n6SmoothingGraphDensity
end Q484.Projection
