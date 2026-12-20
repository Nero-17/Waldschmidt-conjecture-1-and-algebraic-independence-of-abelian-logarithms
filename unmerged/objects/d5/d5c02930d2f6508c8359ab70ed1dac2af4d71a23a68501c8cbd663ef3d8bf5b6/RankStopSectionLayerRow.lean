import Q484.HeightFull.RankStopSectionRoots
namespace Q484.Height
open Q484.Readout
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.HeightFull
open Q484.Height.MarkedProjection Q484.Crystal Q484.Division Q484.Stopping
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
theorem rankStopSectionLayerRow {K L I A : Type} [Field K] [Field L] [Algebra K L]
    [LinearOrder I] [Fintype I] [AddCommGroup A]
    {B G : Over (Spec (.of K))} {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B) (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
    [GrpObj B] [IsCommMonObj B] [GrpObj G] [IsCommMonObj G]
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)] [∀ j, IsMonHom (f j)]
    [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => B) k)] [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ A)
    (M : Type) [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]
    (N : ℕ) [NeZero N] (betti : killedBy N A ≃+ ZMod N × ZMod N)
    (β : killedBy N (schemePoints B (Over.mk (fieldSpecMap K M))) ≃+ ZMod N × ZMod N)
    (basis : killedBy N (schemePoints G (Over.mk (fieldSpecMap K M))) ≃+ TorsionCoords I N)
    (hβ : ∀ z, β z = betti (centerRestrict N identify (torsionProjection N (towerPoints K M L B) z))) :
    let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
    let φ := (schemeFibreEquiv (L := L) f arrow v sq).trans
      (fibreChange identify (fun j => mapFieldPoints (L := L) (f j)))
    let projected := realizedProjection π φ
    (∀ z, (basis z).1 = coordinateKilledBy N I betti
      (torsionProjection N projected (torsionProjection N (towerPoints K M L G) z))) →
    ∀ (x : TorsionCoords I N) (i : I),
      mapFieldPoints (L:=M) (arrow ≫ Pi.π (fun _ : I => B) i) (basis.symm x).val =
        (β.symm (x.1 i)).val := by
  intro π φ projected hproj x i
  have hr := congrArg (coordinateKilledBy N I betti).symm (hproj (basis.symm x))
  rw [AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply] at hr
  have he := congrArg (fun y : killedBy N (I → A) => y.val i) hr.symm
  have hb := congrArg betti.symm (hβ (β.symm (x.1 i)))
  rw [AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply] at hb
  apply towerPoints_injective K M L B
  apply identify.injective
  refine Eq.trans ?_ (he.trans (congrArg Subtype.val hb))
  apply congrArg identify
  apply Additive.toMul.injective
  exact (Category.assoc (towerArrow K M L) (basis.symm x).val.toMul
    (arrow ≫ Pi.π (fun _ : I => B) i)).symm
#print axioms rankStopSectionLayerRow
end Q484.Height
