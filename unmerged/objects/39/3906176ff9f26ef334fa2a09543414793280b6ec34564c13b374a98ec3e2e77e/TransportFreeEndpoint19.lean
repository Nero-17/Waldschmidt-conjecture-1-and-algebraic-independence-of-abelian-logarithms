import Q484.CrystalFull.TransportFreeDerivative
import Q484.CrystalFull.TransportFreeMixed19
namespace Q484.CrystalFull
open Q484.Crystal DividedPowerAlgebra Polynomial KaehlerDifferential
universe u
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency true
noncomputable section
variable {R U B : Type u} [CommRing R] [CommRing U] [CommRing B]
  [Algebra R U] [Algebra R B] {I : Ideal U} {d : DividedPowers I}
  {N : ℕ} {L : Type u} {E : PrimitiveSystem R B U L}
  {pos : 0 < N} {hs : (N : U) = 0}
variable [IsScalarTower R U (DividedPowerAlgebra U U)]
theorem freeEndpointRead (H : TraceChartSystem E I d pos hs) (k i j : L)
    (c : B) (ω : Ω[B⁄R])
    (z : DividedPowerAlgebra U U) (eij : U)
    (hi : freeEval d _ (H.atlas.mem k i) z = E.f i c)
    (hj : freeEval d _ (H.atlas.mem k j) z = eij)
    (closed : (transportFreeDerivative U).choose z +
      (transportMixedPullExists ((transportFreeDerivative U).choose.restrictScalars R)
        (((freePath pos hs).restrictScalars R).comp (H.atlas.path k))).choose ω = 0) :
    ∃ f : ℕ →₀ U,
      pdDiff f + PDSeries.truncEmbed pos hs (traceTruncForm hs (H.atlas.path k) ω) = 0 ∧
      pdEvaluate d (H.atlas.ev k i (AdjoinRoot.root _)) f = E.f i c ∧
      pdEvaluate d (H.atlas.ev k j (AdjoinRoot.root _)) f = eij := by
  let δ := (transportFreeDerivative U).choose
  have hd : ∀ n, δ (dp U (n+1) (1:U)) = dp U n (1:U) :=
    (transportFreeDerivative U).choose_spec
  obtain ⟨e,he⟩ := transportFreeRepr (transportFreeSpan U)
    (evalCoef δ (freeEval d 0 I.zero_mem)) (freeDual_dp d δ hd)
  have hr : δ (freePath pos hs (AdjoinRoot.root _)) = 1 := by
    rw [freePath_root, hd 0, dp_zero]
  refine ⟨e z, ?_, (freeEval_repr d e he _ (H.atlas.mem k i) z).trans hi,
    (freeEval_repr d e he _ (H.atlas.mem k j) z).trans hj⟩
  have h := transportMixedDifferential pos hs (H.atlas.path k) (freePath pos hs) δ
    e.toLinearMap hr (transportFreeShift δ hd e he)
    (transportMixedEdgeConst e.toLinearMap (freePath pos hs) (freeEval d)
      (freeEval_path d pos hs) (freeEval_repr d e he)) _
    (transportMixedPullExists (δ.restrictScalars R)
      (((freePath pos hs).restrictScalars R).comp (H.atlas.path k))).choose_spec ω
  rw [transportFreeShift δ hd e he z, ← h]
  exact (map_add e _ _).symm.trans ((congrArg e closed).trans (map_zero e))
#print axioms freeEndpointRead
end
end Q484.CrystalFull
