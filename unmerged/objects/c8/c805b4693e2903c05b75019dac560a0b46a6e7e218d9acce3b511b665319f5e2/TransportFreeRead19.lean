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
theorem freeMixedRead (H : TraceChartSystem E I d pos hs) (k i j : L)
    (c : B) (ω : Ω[B⁄R])
    (edgeD : (B →ₐ[R] (DividedPowerAlgebra U U)) → (B →ₐ[R] (DividedPowerAlgebra U U)) → (DividedPowerAlgebra U U))
    (edge : (B →ₐ[R] U) → (B →ₐ[R] U) → U)
    (nat : ∀ x hx a b, freeEval d x hx (edgeD a b) =
      edge (((freeEval d x hx).restrictScalars R).comp a)
        (((freeEval d x hx).restrictScalars R).comp b))
    (diag : edge (E.f i) (E.f i) = E.f i c)
    (closed : (transportFreeDerivative U).choose (edgeD ((IsScalarTower.toAlgHom R U (DividedPowerAlgebra U U)).comp (E.f i))
      (((freePath pos hs).restrictScalars R).comp (H.atlas.path k))) +
      (transportMixedPullExists ((transportFreeDerivative U).choose.restrictScalars R)
        (((freePath pos hs).restrictScalars R).comp (H.atlas.path k))).choose ω = 0) :
    ∃ f : ℕ →₀ U,
      pdDiff f + PDSeries.truncEmbed pos hs (traceTruncForm hs (H.atlas.path k) ω) = 0 ∧
      pdEvaluate d (H.atlas.ev k i (AdjoinRoot.root _)) f = E.f i c ∧
      pdEvaluate d (H.atlas.ev k j (AdjoinRoot.root _)) f = edge (E.f i) (E.f j) := by
  obtain ⟨M⟩ := freeMixedData H k i j c ω (transportFreeDerivative U).choose
    (transportFreeDerivative U).choose_spec edgeD edge nat diag closed
  exact M.read
#print axioms freeMixedRead
end
end Q484.CrystalFull
