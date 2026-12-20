import Q484.CrystalFull.Deuring72CMAll

namespace Q484.CrystalFull

/-- The good curve is chosen before the graph.  For any integral graph
on this particular curve, one finite field of definition carries the
curve, the graph and the inverse discriminant. -/
theorem deuring72_model_and_graph {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [Algebra.IsAlgebraic ℚ K] (B : ValuationSubring K) (j : B)
    (L : IntermediateField ℚ K) [FiniteDimensional ℚ L] :
    ∃ W : WeierstrassCurve B, W.IsElliptic ∧ W.c₄^3 = j * W.Δ ∧
      ∀ T : Bool × Bool → MvPolynomial Bool B,
      ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ L ≤ F ∧
        ∃ (V : WeierstrassCurve (integralPart B.toSubring F))
          (U : Bool × Bool → MvPolynomial Bool (integralPart B.toSubring F)),
          V.IsElliptic ∧ V.map (integralPart B.toSubring F).subtype = W ∧
          ∀ i, MvPolynomial.map (integralPart B.toSubring F).subtype (U i) = T i := by
  obtain ⟨W,hW,hj⟩ := deuring72_all_good_models B j
  refine ⟨W,hW,hj,fun T => ?_⟩
  letI : W.IsElliptic := hW
  obtain ⟨F,hF,hL,h⟩ := common_models B.toSubring L (fun _ : Unit => W) (fun _ => T)
  exact ⟨F,hF,hL,h ()⟩

end Q484.CrystalFull
