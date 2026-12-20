import Q484.CrystalFull.TransportRefine
import Q484.Crystal.TraceTransportBasisScalar
import Q484.Crystal.PDOverlapForms

namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {R B C T U V S Y Z : Type u} [CommRing R]
  [CommRing B] [CommRing C] [CommRing T] [CommRing U] [CommRing V] [CommRing S]
  [CommRing Y] [CommRing Z]
  [Algebra R B] [Algebra R C] [Algebra R T] [Algebra R U] [Algebra R V] [Algebra R S]
  [Algebra R Y] [Algebra R Z]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  [Algebra U Z] [Algebra Y Z] [IsScalarTower R U Z] [IsScalarTower R Y Z]
  [Algebra U S] [Algebra Y S] [Algebra V S] [Algebra Z S] [Algebra Y V]
  [IsScalarTower R U S] [IsScalarTower R Y S] [IsScalarTower R V S]
  [IsScalarTower R Z S] [IsScalarTower R Y V]
  [IsScalarTower U Z S] [IsScalarTower Y Z S] [IsScalarTower Y V S]
  (a b : Y) (hab : IsCoprime a b)
  [IsLocalization.Away a Z] [IsLocalization.Away b V]
  [IsLocalization.Away (a*b) S] [IsLocalization.Away (algebraMap Y V a) S]
set_option maxHeartbeats 2000000

noncomputable def transportLeft (R B C T : Type u) [CommRing R] [CommRing B]
    [CommRing C] [CommRing T] [Algebra R B] [Algebra R C] [Algebra R T]
    [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T] :
    (LinearMap.ker (kahlerTotalNext R B C T) ⧸
      cechBoundaries (kahlerTotalD R B C T) _ (kahlerTotalSquare R B C T)) →ₗ[R]
      (Ω[B⁄R] ⧸ LinearMap.range (D R B).toLinearMap) := by
  let m := (LinearMap.fst R Ω[B⁄R] Ω[C⁄R]).comp
    ((LinearMap.fst R (Ω[B⁄R] × Ω[C⁄R]) T).comp (LinearMap.ker (kahlerTotalNext R B C T)).subtype)
  refine Submodule.mapQ _ _ m ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨x.1,rfl⟩

theorem transport_refine_read (P : TraceCechBasis R B C T) (Q : TraceCechBasis R U Y Z)
    (f : B →ₐ[R] U) (g : C →ₐ[R] V) (h : T →ₐ[R] S)
    (hl : ∀ x, h (algebraMap B T x) = algebraMap U S (f x))
    (hr : ∀ y, h (algebraMap C T y) = algebraMap V S (g y))
    (p q : R × R)
    (eq : (curveCechForms R U V S) (traceScalarHomologyOfMaps R f g h hl hr (P.equiv p)) =
      transportRefine R U Y Z V S a b hab (curveCechForms R U Y Z (Q.equiv q))) :
    ∃ x, pdPull f (P.vector p).val.1.1 - (Q.vector q).val.1.1 = D R U x := by
  letI : Algebra B U := f.toRingHom.toAlgebra
  letI : IsScalarTower R B U := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  letI : Algebra C V := g.toRingHom.toAlgebra
  letI : IsScalarTower R C V := IsScalarTower.of_algebraMap_eq fun r => (g.commutes r).symm
  letI : Algebra T S := h.toRingHom.toAlgebra
  letI : IsScalarTower R T S := IsScalarTower.of_algebraMap_eq fun r => (h.commutes r).symm
  change curveCechForms R U V S (traceScalarHomology R R B C T U V S hl hr (P.equiv p)) = _ at eq
  simp only [traceScalarHomology,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply,trace_basis_forms_equiv] at eq
  have e := congrArg (transportLeft R U V S) eq
  change Submodule.Quotient.mk (p := LinearMap.range (D R U).toLinearMap)
      (pdPull f (P.vector p).val.1.1) = Submodule.Quotient.mk (Q.vector q).val.1.1 at e
  rw [Submodule.Quotient.eq] at e
  obtain ⟨x,hx⟩ := e
  exact ⟨x,hx.symm⟩

end Q484.Crystal
