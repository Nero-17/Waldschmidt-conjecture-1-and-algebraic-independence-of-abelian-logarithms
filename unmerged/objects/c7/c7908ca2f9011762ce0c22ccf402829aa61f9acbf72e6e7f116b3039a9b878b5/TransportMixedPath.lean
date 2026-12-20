import Q484.CrystalFull.TransportAugmentedRead
import Q484.CrystalFull.TransportMixedDifferential
import Q484.CrystalFull.TransportMixedEdge
namespace Q484.CrystalFull
open Q484.Crystal Polynomial KaehlerDifferential
universe u
set_option maxHeartbeats 5500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true

noncomputable section
variable {R U B D : Type u} [CommRing R] [CommRing U] [CommRing B] [CommRing D]
  [Algebra R U] [Algebra R B] [Algebra U D] [Algebra R D] [IsScalarTower R U D]
  {I : Ideal U} {d : DividedPowers I} {N : ℕ} {L : Type u}
  {E : PrimitiveSystem R B U L} {pos : 0 < N} {hs : (N : U) = 0}

theorem transportMixedPath (H : TraceChartSystem E I d pos hs) (k i j : L)
    (repr : D →ₗ[U] (ℕ →₀ U)) (φ : AdjoinRoot (X^N : U[X]) →ₐ[U] D)
    (ev : ∀ x : U, x ∈ I → D →ₐ[U] U)
    (hev : ∀ x hx, ev x hx (φ (AdjoinRoot.root _)) = x)
    (eval_repr : ∀ x hx z, pdEvaluate d x (repr z) = ev x hx z)
    (edgeD : (B →ₐ[R] D) → (B →ₐ[R] D) → D)
    (edge : (B →ₐ[R] U) → (B →ₐ[R] U) → U)
    (nat : ∀ x hx a b, ev x hx (edgeD a b) =
      edge (((ev x hx).restrictScalars R).comp a) (((ev x hx).restrictScalars R).comp b))
    (c : B) (diag : edge (E.f i) (E.f i) = E.f i c)
    (δ : Derivation U D D) (hroot : δ (φ (AdjoinRoot.root _)) = 1)
    (hshift : ∀ x, pdDiff (repr x) = repr (δ x))
    (hconst : ∀ F : U[X], repr (φ (AdjoinRoot.mk (X^N : U[X]) F)) 0 = F.coeff 0)
    (pull : Ω[B⁄R] →ₗ[R] D)
    (hpair : ∀ (x y : B), pull (x • KaehlerDifferential.D R B y) =
      φ (H.atlas.path k x) * δ (φ (H.atlas.path k y)))
    (ω : Ω[B⁄R])
    (closed : δ (edgeD ((IsScalarTower.toAlgHom R U D).comp (E.f i))
      ((φ.restrictScalars R).comp (H.atlas.path k))) + pull ω = 0) :
    ∃ f : ℕ →₀ U,
      pdDiff f + PDSeries.truncEmbed pos hs (traceTruncForm hs (H.atlas.path k) ω) = 0 ∧
      pdEvaluate d (H.atlas.ev k i (AdjoinRoot.root _)) f = E.f i c ∧
      pdEvaluate d (H.atlas.ev k j (AdjoinRoot.root _)) f = edge (E.f i) (E.f j) := by
  refine ⟨repr (edgeD ((IsScalarTower.toAlgHom R U D).comp (E.f i))
    ((φ.restrictScalars R).comp (H.atlas.path k))), ?_, ?_⟩
  · rw [hshift, ← transportMixedDifferential pos hs (H.atlas.path k) φ δ repr
      hroot hshift hconst pull hpair ω, ← map_add, closed, map_zero]
  · exact transportMixedEdge H k i j repr φ ev hev eval_repr edgeD edge nat c diag
#print axioms transportMixedPath
end
end Q484.CrystalFull
