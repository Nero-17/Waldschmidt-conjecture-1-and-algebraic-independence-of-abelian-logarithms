import Q484.CrystalFull.TransportModelGridSide20
namespace Q484.CrystalFull
open Q484.Crystal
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
theorem pdGridSource20 {W : WeierstrassCurve.Affine R} [W.IsElliptic]
    {L M J : Type u}
    (P : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) B C T L M J)
    (i : L) (j : M) (v : R × R)
    (hl : P.left.pull i = freeFormPull (P.left.f i))
    (hr : P.right.pull j = freeFormPull (P.right.f j)) :
    let u := P.oneMap i j ((traceTransportBasis W).vector v).val
    ∃ (s : B) (t : C) (w : Ω[A⁄R]),
      algebraMap B T s - algebraMap C T t = u.2 ∧
      Ωm A B w = u.1.1 - D R B s ∧ Ωm A C w = u.1.2 - D R C t ∧
      curveCechForms R B C T (P.homologyMap i j ((traceTransportBasis W).equiv v)) =
        kahlerAffineEquiv R B C T a b hab (Submodule.Quotient.mk w) ∧
      (∀ {Z H S : Type u} [CommRing Z] [CommRing H] [CommRing S]
        [Algebra R Z] [Algebra R H] [Algebra R S] [Algebra A Z] [Algebra Z H] [Algebra H S]
        [IsScalarTower R A Z] [IsScalarTower R Z H] [IsScalarTower R H S]
        (r : B →ₐ[R] S),
        r.comp (IsScalarTower.toAlgHom R A B) =
          (IsScalarTower.toAlgHom R H S).comp ((IsScalarTower.toAlgHom R Z H).comp
            (IsScalarTower.toAlgHom R A Z)) →
        Ωm H S (Ωm Z H (Ωm A Z w)) =
          freeFormPull (r.comp (P.left.f i)) (((traceTransportBasis W).vector v).val.1.1) -
            D R S (r s)) ∧
      (∀ {Z H S : Type u} [CommRing Z] [CommRing H] [CommRing S]
        [Algebra R Z] [Algebra R H] [Algebra R S] [Algebra A Z] [Algebra Z H] [Algebra H S]
        [IsScalarTower R A Z] [IsScalarTower R Z H] [IsScalarTower R H S]
        (r : C →ₐ[R] S),
        r.comp (IsScalarTower.toAlgHom R A C) =
          (IsScalarTower.toAlgHom R H S).comp ((IsScalarTower.toAlgHom R Z H).comp
            (IsScalarTower.toAlgHom R A Z)) →
        Ωm H S (Ωm Z H (Ωm A Z w)) =
          freeFormPull (r.comp (P.right.f j)) (((traceTransportBasis W).vector v).val.1.2) -
            D R S (r t)) := by
  intro u
  obtain ⟨s,t,w,st,wx,wy,cl⟩ := arrowMergeClass20 R a b hab P i j v
  refine ⟨s,t,w,st,wx,wy,cl,?_,?_⟩
  · intro Z H S _ _ _ _ _ _ _ _ _ _ _ _ r comm
    apply pdGridSide20 w _ _ s r comm
    rw [← hl]
    exact wx
  · intro Z H S _ _ _ _ _ _ _ _ _ _ _ _ r comm
    apply pdGridSide20 w _ _ t r comm
    rw [← hr]
    exact wy
#print axioms pdGridSource20
end Q484.CrystalFull
