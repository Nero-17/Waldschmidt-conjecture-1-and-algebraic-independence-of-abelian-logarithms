import Q484.CrystalFull.TransportFlip
import Q484.Crystal.TraceTransportRealizedMaps

namespace Q484.Crystal
universe u
variable (R B C T V S U H : Type u)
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

noncomputable def transportDoubleRefine (hab : IsCoprime a b) (hcd : IsCoprime c d) :
    (curveCech R B C T).homology ≃ₗ[R] (curveCech R U V H).homology :=
  (curveCechForms R B C T).trans <|
    (transportRefine R B C T V S a b hab).trans <|
    (transportFlip R B V S).trans <|
    (transportRefine R V B S U H c d hcd).trans <|
    (transportFlip R V U H).trans (curveCechForms R U V H).symm

noncomputable def transportDoublePull (hab : IsCoprime a b) (hcd : IsCoprime c d)
    {X Y Z : Type u} [CommRing X] [CommRing Y] [CommRing Z]
    [Algebra R X] [Algebra R Y] [Algebra R Z] [Algebra X Z] [Algebra Y Z]
    [IsScalarTower R X Z] [IsScalarTower R Y Z]
    (f : X →ₐ[R] U) (g : Y →ₐ[R] V) (h : Z →ₐ[R] H)
    (hf : ∀ x, h (algebraMap X Z x) = algebraMap U H (f x))
    (hg : ∀ y, h (algebraMap Y Z y) = algebraMap V H (g y)) :
    (curveCech R X Y Z).homology →ₗ[R] (curveCech R B C T).homology :=
  (transportDoubleRefine R B C T V S U H a b c d hab hcd).symm.toLinearMap.comp
    (traceScalarHomologyOfMaps R f g h hf hg)

end Q484.Crystal
