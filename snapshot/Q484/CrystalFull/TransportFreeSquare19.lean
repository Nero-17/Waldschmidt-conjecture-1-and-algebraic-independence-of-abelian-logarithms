import Q484.CrystalFull.TransportMixedEdge
import Q484.CrystalFull.TransportFreeEval
namespace Q484.CrystalFull
open Q484.Crystal Polynomial
universe u
variable {R B U : Type u} [CommRing R] [CommRing B] [CommRing U]
    [Algebra R B] [Algebra R U] {L : Type*} {N : ℕ} {E : PrimitiveSystem R B U L}
    {I : Ideal U} {d : DividedPowers I} {pos : 0 < N} {hs : (N : U) = 0}

theorem freeEndpointSquare (H : TraceChartSystem E I d pos hs) (k i l : L) :
    ((freeEval d _ (H.atlas.mem k l)).restrictScalars R).comp
      ((IsScalarTower.toAlgHom R U (DividedPowerAlgebra U U)).comp (E.f i)) = E.f i ∧
    ((freeEval d _ (H.atlas.mem k l)).restrictScalars R).comp
      (((freePath pos hs).restrictScalars R).comp (H.atlas.path k)) = E.f l := by
  have he : (freeEval d _ (H.atlas.mem k l)).comp (freePath pos hs) = H.atlas.ev k l := by
    ext
    exact freeEval_path d pos hs _ (H.atlas.mem k l)
  constructor
  · ext z
    exact (freeEval d _ (H.atlas.mem k l)).commutes (E.f i z)
  · ext z
    change ((freeEval d _ (H.atlas.mem k l)).comp (freePath pos hs)) (H.atlas.path k z) = E.f l z
    rw [he, H.atlas.target, H.ef]

#print axioms freeEndpointSquare
end Q484.CrystalFull
