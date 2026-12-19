import Q484.Crystal.TraceTransportFrobSpec
import Q484.Crystal.TraceTransportBasis
import Q484.Crystal.TraceTransportRowMatrix
namespace Q484.Crystal
universe u
variable {R : Type u} [CommRing R] {I : Ideal R} {g : DividedPowers I} {N : ℕ}
variable {X Y Z : Type u} [CommRing X] [CommRing Y] [CommRing Z]
  [Algebra R X] [Algebra R Y] [Algebra R Z]
  [Algebra X Z] [Algebra Y Z] [IsScalarTower R X Z] [IsScalarTower R Y Z]
  {L M J : Type*}
variable {W : WeierstrassCurve.Affine R} [W.IsElliptic]

noncomputable def transportLiftMatrix {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
    (a : (R × R) ≃ₗ[R] A) (b : (R × R) ≃ₗ[R] B) (f : A →ₗ[R] B) :=
  traceTransportRowMatrix (b.symm.toLinearMap.comp (f.comp a.toLinearMap))

set_option maxHeartbeats 3500000 in
theorem transport_lift_composite
    {U V S : Type u} [CommRing U] [CommRing V] [CommRing S]
    [Algebra R U] [Algebra R V] [Algebra R S] [Algebra U S] [Algebra V S]
    [IsScalarTower R U S] [IsScalarTower R V S]
    {A B C D E F : Type*}
    (P : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) U V S A B C)
    (Q : PrimitiveCover R U V S X Y Z D E F)
    (H : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) X Y Z L M J)
    (i : A) (j : B) (k : D) (m : E) (r : L) (s : M)
    (hP : P.realized g N) (hQ : Q.realized g N) (hH : H.realized g N)
    (left : ∃ l, ∀ x, H.left.f l x = Q.left.f k (P.left.f i x))
    (right : ∃ l, ∀ y, H.right.f l y = Q.right.f m (P.right.f j y))
    (mid : (R × R) ≃ₗ[R] (curveCech R U V S).homology)
    (last : (R × R) ≃ₗ[R] (curveCech R X Y Z).homology) :
    transportLiftMatrix (traceTransportBasis W).equiv mid (P.homologyMap i j) *
      transportLiftMatrix mid last (Q.homologyMap k m) =
    transportLiftMatrix (traceTransportBasis W).equiv last (H.homologyMap r s) := by
  obtain ⟨l,hl⟩ := left
  obtain ⟨t,ht⟩ := right
  letI := trace_transport_overlap_localization W
  rw [H.homology_independent l t r s,
    trace_transport_realized_compose P Q H i j k m l t hP hQ hH hl ht W (traceFrobY W) (traceFrobZ W)]
  unfold transportLiftMatrix
  rw [← traceTransportRowMatrix_comp]
  apply congrArg traceTransportRowMatrix
  ext x <;> simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]

#print axioms transport_lift_composite
end Q484.Crystal
