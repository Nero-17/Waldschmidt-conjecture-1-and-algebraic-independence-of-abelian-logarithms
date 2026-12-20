import Q484.HeightFull.RankStopBetti
import Q484.HeightComplex.MarkedTowerBetti
import Q484.HeightComplex.RankArchJointTorsion
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Readout
open Q484.Height Q484.Crystal WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2600000
variable {K M L I : Type} [Field K] [Field M] [Field L]
    [Algebra K M] [Algebra K L] [Algebra M L] [IsScalarTower K M L]
    [CharZero M] [LinearOrder I] [Fintype I]
    {A : AbelianVariety K} (E : VectorExtension A)
    {G G₀ : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj G₀] [IsCommMonObj G₀]
    (u₀ : G₀ ⟶ (∏ᶜ fun _ : I => A.variety))
    [∀ i, IsMonHom (u₀ ≫ Pi.π (fun _ : I => A.variety) i)]
    (r₀ : G ⟶ G₀) (vE : G ⟶ ∏ᶜ fun _ : I => E.total)
    (joint : IsPullback r₀ vE u₀ (Pi.lift fun i => Pi.π (fun _ : I => E.total) i ≫ E.projection))
    [IsMonHom r₀] [∀ i, IsMonHom (vE ≫ Pi.π (fun _ : I => E.total) i)]
include joint
theorem rankStopBettiSquare (z : schemePoints G (Over.mk (fieldSpecMap K M))) (i : I) :
    mapFieldPoints (u₀ ≫ Pi.π (fun _ : I => A.variety) i)
      (towerPoints K M L G₀ (mapFieldPoints r₀ z)) =
    towerPoints K M L A.variety (E.project _
      (mapFieldPoints (vE ≫ Pi.π (fun _ : I => E.total) i) z)) := by
  apply Additive.toMul.injective
  change (towerArrow K M L ≫ z.toMul ≫ r₀) ≫ u₀ ≫ Pi.π _ i =
    towerArrow K M L ≫ (z.toMul ≫ vE ≫ Pi.π _ i) ≫ E.projection
  simp only [Category.assoc]
  rw [← Category.assoc r₀ u₀,joint.w]
  simp only [Category.assoc,Pi.lift_comp_π]

theorem rankStopBettiScheme
    (W : WeierstrassCurve.Affine K) [DecidableEq L] [Algebra L ℂ]
    (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
    (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
    (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
    (N : ℕ) [NeZero N] (ha : Nat.card (killedBy N (Point (W.baseChange L))) = N ^ 2)
    (identify : A.pointsOver L ≃+ Point (W.baseChange L))
    (basis : killedBy N (schemePoints G (Over.mk (fieldSpecMap K M))) ≃+ TorsionCoords I N)
    (β : killedBy N (A.pointsOver M) ≃+ ZMod N × ZMod N)
    (hbase : ∀ x i, E.project _ (mapFieldPoints (vE ≫ Pi.π (fun _ : I => E.total) i)
      (basis.symm x).val) = (β.symm (x.1 i)).val)
    (hβ : ∀ v : ℤ × ℤ, complexPointEmbedding W L
      (identify (towerPoints K M L A.variety (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val)) =
        exp (Λ v / (N : ℂ))) :
    let e := AddEquiv.ofBijective _ (rankArchJointTorsion (F:=M) (N:=N) E u₀ r₀ vE joint)
    let p := AddMonoidHom.pi (fun i => identify.toAddMonoidHom.comp
      (mapFieldPoints (L:=L) (u₀ ≫ Pi.π (fun _ : I => A.variety) i)))
    (∀ z, β z = algebraicBettiBasis W L exp Λ hexp hinj exactness N (NeZero.ne N) ha
      (centerRestrict N identify (torsionProjection N (towerPoints K M L A.variety) z))) ∧
    ∀ z, ((e.symm.trans basis) z).1 = coordinateKilledBy N I
      (algebraicBettiBasis W L exp Λ hexp hinj exactness N (NeZero.ne N) ha)
      (torsionProjection N p (torsionProjection N (towerPoints K M L G₀) z)) := by
  intro e p
  let emb := fun b => complexPointEmbedding W L (identify (towerPoints K M L A.variety b))
  let base := AddMonoidHom.pi (fun i => (E.project _).comp
    (mapFieldPoints (L:=M) (vE ≫ Pi.π (fun _ : I => E.total) i)))
  refine ⟨rankStopPureBetti W L exp Λ hexp hinj exactness N ha β
    (towerPoints K M L A.variety) identify emb hβ (fun _ => rfl), ?_⟩
  exact rankStopBetti W L exp Λ hexp hinj exactness N ha basis β base (mapFieldPoints r₀)
    e (fun _ => rfl) (towerPoints K M L G₀) p emb hbase hβ (fun z i =>
      congrArg (complexPointEmbedding W L) (congrArg identify
        (rankStopBettiSquare (L:=L) E u₀ r₀ vE joint z i)))

#print axioms rankStopBettiScheme
end Q484.HeightFull
