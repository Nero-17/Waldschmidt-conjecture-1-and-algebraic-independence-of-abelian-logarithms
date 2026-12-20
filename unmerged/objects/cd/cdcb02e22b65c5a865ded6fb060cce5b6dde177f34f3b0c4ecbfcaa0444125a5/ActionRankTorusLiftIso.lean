import Q484.HeightFull.GoodOpenTorus
open CategoryTheory Q484.Height.IntegralTorus
namespace Q484.HeightFull

theorem actionRankTorusLiftIso (R K J : Type) [CommRing R] [CommRing K] [Algebra R K] :
    IsIso (torusLift R K J) := by
  rw [← torusBaseChangeIso_hom]
  infer_instance

theorem actionRankTorusLiftEpi (R K J : Type) [CommRing R] [CommRing K] [Algebra R K] :
    Epi (torusLift R K J) := by
  have := actionRankTorusLiftIso R K J
  infer_instance

#print axioms actionRankTorusLiftIso
#print axioms actionRankTorusLiftEpi
end Q484.HeightFull
