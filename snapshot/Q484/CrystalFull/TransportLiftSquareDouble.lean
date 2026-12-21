import Q484.CrystalFull.TransportLiftSquarePure
import Q484.CrystalFull.TransportLiftSquare
import Q484.CrystalFull.TransportDoubleRefine
import Q484.CrystalFull.TransportRefineRead

namespace Q484.Crystal
open KaehlerDifferential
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


noncomputable def transportDoubleCover :
    PrimitiveCover R B C T U V H PUnit.{u+1} PUnit.{u+1} PUnit.{u+1} :=
  transportPureCover (IsScalarTower.toAlgHom R B U) (IsScalarTower.toAlgHom R C V)
    ((IsScalarTower.toAlgHom R S H).comp (IsScalarTower.toAlgHom R T S))
    (by intro x; change algebraMap S H (algebraMap T S (algebraMap B T x)) = algebraMap U H (algebraMap B U x)
        rw [← IsScalarTower.algebraMap_apply B T S,← IsScalarTower.algebraMap_apply B S H,← IsScalarTower.algebraMap_apply B U H])
    (by intro x; change algebraMap S H (algebraMap T S (algebraMap C T x)) = algebraMap V H (algebraMap C V x)
        rw [← IsScalarTower.algebraMap_apply C T S,IsScalarTower.algebraMap_apply C V S,
          ← IsScalarTower.algebraMap_apply V S H])

theorem transport_double_cover_eq (hab : IsCoprime a b) (hcd : IsCoprime c d) :
    (transportDoubleCover (R:=R) (B:=B) (C:=C) (T:=T) (S:=S) (U:=U) (V:=V) (H:=H)).homologyMap
      PUnit.unit PUnit.unit = (transportDoubleRefine R B C T V S U H a b c d hab hcd).toLinearMap := by
  apply LinearMap.ext
  intro w
  apply (curveCechForms R U V H).injective
  simp only [PrimitiveCover.homologyMap,transportDoubleRefine,LinearEquiv.trans_apply,
    LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  generalize curveCechForms R B C T w = v
  induction v using Submodule.Quotient.induction_on with
  | _ z =>
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    change ((pdPull (IsScalarTower.toAlgHom R B U) z.val.1.1,
      pdPull (IsScalarTower.toAlgHom R C V) z.val.1.2),algebraMap S H (algebraMap T S z.val.2) - 0) =
      ((KaehlerDifferential.map R R B U z.val.1.1,KaehlerDifferential.map R R C V z.val.1.2),
        -algebraMap S H (-algebraMap T S z.val.2))
    rw [transport_pd_tower,transport_pd_tower,sub_zero,map_neg,neg_neg]

end Q484.Crystal
