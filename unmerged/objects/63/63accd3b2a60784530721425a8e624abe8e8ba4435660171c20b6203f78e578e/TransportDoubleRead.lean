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

theorem transport_double_read (hab : IsCoprime a b) (hcd : IsCoprime c d)
    {X Y Z : Type u} [CommRing X] [CommRing Y] [CommRing Z]
    [Algebra R X] [Algebra R Y] [Algebra R Z] [Algebra X Z] [Algebra Y Z]
    [IsScalarTower R X Z] [IsScalarTower R Y Z]
    (f : X →ₐ[R] U) (g : Y →ₐ[R] V) (h : Z →ₐ[R] H)
    (hf : ∀ x, h (algebraMap X Z x) = algebraMap U H (f x))
    (hg : ∀ y, h (algebraMap Y Z y) = algebraMap V H (g y))
    (P : TraceCechBasis R X Y Z) (Q : TraceCechBasis R B C T) (p q : R × R)
    (eq : transportDoublePull R B C T V S U H a b c d hab hcd f g h hf hg (P.equiv p) =
      Q.equiv q) :
    ∃ x, pdPull f (P.vector p).val.1.1 -
      KaehlerDifferential.map R R B U (Q.vector q).val.1.1 = D R U x := by
  let m := transportDoubleRefine R B C T V S U H a b c d hab hcd
  change m.symm (traceScalarHomologyOfMaps R f g h hf hg (P.equiv p)) = Q.equiv q at eq
  have e := congrArg (curveCechForms R U V H) (m.symm_apply_eq.mp eq)
  letI : Algebra X U := f.toRingHom.toAlgebra
  letI : IsScalarTower R X U := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  letI : Algebra Y V := g.toRingHom.toAlgebra
  letI : IsScalarTower R Y V := IsScalarTower.of_algebraMap_eq fun r => (g.commutes r).symm
  letI : Algebra Z H := h.toRingHom.toAlgebra
  letI : IsScalarTower R Z H := IsScalarTower.of_algebraMap_eq fun r => (h.commutes r).symm
  change curveCechForms R U V H (traceScalarHomology R R X Y Z U V H hf hg (P.equiv p)) = _ at e
  simp only [m,transportDoubleRefine,LinearEquiv.trans_apply,traceScalarHomology,
    LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,trace_basis_forms_equiv] at e
  have r := congrArg (transportLeft R U V H) e
  change Submodule.Quotient.mk (p := LinearMap.range (D R U).toLinearMap)
      (pdPull f (P.vector p).val.1.1) = Submodule.Quotient.mk
        (KaehlerDifferential.map R R B U (Q.vector q).val.1.1) at r
  rw [Submodule.Quotient.eq] at r
  obtain ⟨x,hx⟩ := r
  exact ⟨x,hx.symm⟩

end Q484.Crystal
