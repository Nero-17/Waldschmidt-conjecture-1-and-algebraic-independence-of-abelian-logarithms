import Q484.HeightFull.MarkedTowerBases
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open IntegralTorus Q484.Readout Q484.Geometry
set_option maxHeartbeats 2000000
variable {I K F L A : Type} [LinearOrder I] [Fintype I]
  [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L] [Algebra F L]
  [IsScalarTower K F L] [AddCommGroup A]
  {G B : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

theorem rankArchTowerBasis (f : I → (G ⟶ B)) [∀ i, IsMonHom (f i)]
    (identify : fieldRows B L ≃+ A)
    (projected : fieldRows G L →+ (I → A))
    (hproj : ∀ y i, identify (mapFieldPoints (f i) y) = projected y i)
    {N : ℕ} [NeZero N]
    (betti : killedBy N A ≃+ ZMod N × ZMod N)
    (β : killedBy N (fieldRows B F) ≃+ ZMod N × ZMod N)
    (basis : killedBy N (fieldRows G F) ≃+ TorsionCoords I N)
    (hb : ∀ z, β z = betti (centerRestrict N identify
      (torsionProjection N (towerPoints K F L B) z)))
    (ht : ∀ z, (basis z).1 = coordinateKilledBy N I betti
      (torsionProjection N projected (torsionProjection N (towerPoints K F L G) z))) :
    ∀ (a : TorsionCoords I N) (i : I),
      mapFieldPoints (f i) (basis.symm a).val = (β.symm (a.1 i)).val := by
  intro a i
  let z := basis.symm a
  have hz := congrFun (ht z) i
  rw [show basis z = a from basis.apply_symm_apply a] at hz
  have eq : β (torsionProjection N (mapFieldPoints (f i)) z) = a.1 i := by
    rw [hb,hz]
    apply congrArg betti
    apply Subtype.ext
    change identify (towerPoints K F L B (mapFieldPoints (f i) z.val)) =
      projected (towerPoints K F L G z.val) i
    rw [← hproj]
    apply congrArg identify
    apply Additive.toMul.injective
    exact (Category.assoc (towerArrow K F L) z.val.toMul (f i)).symm
  exact congrArg Subtype.val (β.injective (eq.trans (β.apply_symm_apply _).symm))

#print axioms rankArchTowerBasis
end Q484.Height
