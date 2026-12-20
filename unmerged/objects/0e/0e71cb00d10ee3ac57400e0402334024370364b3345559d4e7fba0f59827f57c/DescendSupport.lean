import Q484.HeightFull.RankStopProductBase

namespace Q484.HeightFull
open Q484.Geometry ProductBase CategoryTheory AlgebraicGeometry CategoryTheory.Limits

theorem descendSupport {L : Type} [Field L] (B : AbelianVariety L)
    (K : Type) [Field K] [Algebra L K] [IsAlgClosed K]
    {U V : Set ↥(pullback B.variety.hom (fieldSpecMap L K) : Scheme)}
    (hU : IsClosed U) (hV : IsClosed V)
    (h : ∀ x : B.pointsOver K, baseSupport B K x ∈ U ↔ baseSupport B K x ∈ V) :
    U = V := by
  have : JacobsonSpace ↥(pullback B.variety.hom (fieldSpecMap L K) : Scheme) :=
    LocallyOfFiniteType.jacobsonSpace (pullback.snd B.variety.hom (fieldSpecMap L K))
  have e : U ∩ closedPoints _ = V ∩ closedPoints _ := by
    ext z
    simp only [Set.mem_inter_iff]
    constructor
    · rintro ⟨hu,hz⟩
      obtain ⟨x,rfl⟩ := baseSupport_of_closed B K z hz
      exact ⟨(h x).mp hu,hz⟩
    · rintro ⟨hv,hz⟩
      obtain ⟨x,rfl⟩ := baseSupport_of_closed B K z hz
      exact ⟨(h x).mpr hv,hz⟩
  have he := congrArg closure e
  rwa [JacobsonSpace.closure_inter_closedPoints_eq_closure hU.isLocallyClosed,
    JacobsonSpace.closure_inter_closedPoints_eq_closure hV.isLocallyClosed,
    hU.closure_eq, hV.closure_eq] at he

#print axioms descendSupport
end Q484.HeightFull
