import Q484.CrystalFull.TransportArrowMergeClass20
namespace Q484.Crystal
open KaehlerDifferential
universe u
variable (R : Type u) [CommRing R] {A B C T : Type u}
  [CommRing A] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra A B] [Algebra A C] [Algebra A T] [Algebra B T] [Algebra C T]
  [IsScalarTower R A B] [IsScalarTower R A C] [IsScalarTower R A T]
  [IsScalarTower R B T] [IsScalarTower R C T]
  [IsScalarTower A B T] [IsScalarTower A C T]
  (a b : A) (hab : IsCoprime a b)
  [IsLocalization.Away a B] [IsLocalization.Away b C]
  [IsLocalization.Away (a*b) T] [IsLocalization.Away (algebraMap A C a) T]
local notation "Ωm" => KaehlerDifferential.map R R
set_option maxHeartbeats 3000000
include hab in
theorem arrowMergeUniform20 {W : WeierstrassCurve.Affine R} [W.IsElliptic]
    {L M J : Type u}
    (P : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) B C T L M J)
    (i : L) (j : M) (v : R × R) :
    ∃ (s : B) (t : C) (w : Ω[A⁄R]),
      ∀ (k : L) (m : M),
      let z := ((traceTransportBasis W).vector v).val
      let u := P.oneMap k m z
      let s := s + P.left.integral i k z.1.1
      let t := t + P.right.integral j m z.1.2
      algebraMap B T s - algebraMap C T t = u.2 ∧
      Ωm A B w = u.1.1 - D R B s ∧ Ωm A C w = u.1.2 - D R C t ∧
      curveCechForms R B C T (P.homologyMap k m ((traceTransportBasis W).equiv v)) =
        kahlerAffineEquiv R B C T a b hab (Submodule.Quotient.mk w) := by
  obtain ⟨s,t,w,st,wx,wy,cl⟩ := arrowMergeClass20 R a b hab P i j v
  refine ⟨s,t,w,?_⟩
  intro k m z u s' t'
  have diff := P.change_lift i j k m z.1.1 z.1.2 z.2 ((traceTransportBasis W).vector v).property
  have eq : u.2 - (P.oneMap i j z).2 =
      algebraMap B T (P.left.integral i k z.1.1) - algebraMap C T (P.right.integral j m z.1.2) :=
    congrArg Prod.snd diff
  refine ⟨?_,?_,?_,?_⟩
  · change algebraMap B T s - algebraMap C T t = (P.oneMap i j z).2 at st
    unfold s' t'
    rw [map_add,map_add,sub_eq_iff_eq_add.mp eq,← st]
    abel
  · change Ωm A B w = P.left.pull k z.1.1 - D R B (s + P.left.integral i k z.1.1)
    change Ωm A B w = P.left.pull i z.1.1 - D R B s at wx
    rw [wx,map_add,P.left.dI]
    abel
  · change Ωm A C w = P.right.pull m z.1.2 - D R C (t + P.right.integral j m z.1.2)
    change Ωm A C w = P.right.pull j z.1.2 - D R C t at wy
    rw [wy,map_add,P.right.dI]
    abel
  · rw [P.homology_independent i j k m]
    exact cl
#print axioms arrowMergeUniform20
end Q484.Crystal
