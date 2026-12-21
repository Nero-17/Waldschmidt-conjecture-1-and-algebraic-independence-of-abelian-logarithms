import Q484.CrystalFull.TransportLiftSquareDouble
namespace Q484.Crystal
universe u
variable {R B C T V S U H : Type u}
  [CommRing R] [CommRing B] [CommRing C] [CommRing T] [CommRing V] [CommRing S]
  [CommRing U] [CommRing H]
  [Algebra R B] [Algebra R C] [Algebra R T] [Algebra R V] [Algebra R S]
  [Algebra R U] [Algebra R H]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  [Algebra B S] [Algebra C S] [Algebra V S] [Algebra T S] [Algebra C V]
  [IsScalarTower R B S] [IsScalarTower R C S] [IsScalarTower R V S]
  [IsScalarTower R T S] [IsScalarTower R C V]
  [IsScalarTower B T S] [IsScalarTower C T S] [IsScalarTower C V S]
  [Algebra V H] [Algebra B H] [Algebra U H] [Algebra S H] [Algebra B U]
  [IsScalarTower R V H] [IsScalarTower R B H] [IsScalarTower R U H]
  [IsScalarTower R S H] [IsScalarTower R B U]
  [IsScalarTower V S H] [IsScalarTower B S H] [IsScalarTower B U H]
  (a b : C) (c d : B)
  [IsLocalization.Away a T] [IsLocalization.Away b V]
  [IsLocalization.Away (a*b) S] [IsLocalization.Away (algebraMap C V a) S]
  [IsLocalization.Away c S] [IsLocalization.Away d U]
  [IsLocalization.Away (c*d) H] [IsLocalization.Away (algebraMap B U c) H]
set_option maxHeartbeats 2400000



theorem transport_double_pure (hab : IsCoprime a b) (hcd : IsCoprime c d)
    {I : Ideal R} {g : DividedPowers I} {N : ℕ} {L M J : Type*}
    (P : PrimitiveCover R B C T U V H L M J) (hp : P.realized g N)
    (basis : (R × R) ≃ₗ[R] (curveCech R B C T).homology) :
    let refineMap := transportDoubleRefine R B C T V S U H a b c d hab hcd
    let F := transportDoubleCover (R:=R) (B:=B) (C:=C) (T:=T) (S:=S) (U:=U) (V:=V) (H:=H)
    F.realized g N ∧ transportLiftMatrix basis (basis.trans refineMap)
      (F.homologyMap PUnit.unit PUnit.unit) = 1 := by
  intro refineMap F
  obtain ⟨K,e,pos,hn,base,pd,_⟩ := hp.2.2
  constructor
  · unfold F transportDoubleCover
    exact transport_pure_realized _ _ _ _ _ g e pos hn base pd
  · have eq : F.homologyMap PUnit.unit PUnit.unit = refineMap.toLinearMap :=
      transport_double_cover_eq a b c d hab hcd
    rw [eq]
    unfold transportLiftMatrix
    rw [← traceTransportRowMatrix_id]
    apply congrArg traceTransportRowMatrix
    apply LinearMap.ext
    intro x
    exact (basis.trans refineMap).symm_apply_apply x

#print axioms transport_double_pure
end Q484.Crystal
