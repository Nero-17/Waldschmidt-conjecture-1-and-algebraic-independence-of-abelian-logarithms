import Q484.HeightFull.RankStopAction
import Q484.HeightFull.RankStopRoot
import Q484.HeightFull.RankStopBettiScheme
import Q484.HeightFull.FrequencyGalois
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
open Q484.Height.IntegralTorus Q484.Stopping Q484.Upper Q484.Main
theorem rankStopMilneModel
    [Algebra M ℂ] [Algebra L ℂ] [IsScalarTower M L ℂ] [IsAlgClosed L]
    {S : PairIndex I → Over (Spec (.of K))} [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    (v : ∀ j, G₀ ⟶ S j) [∀ j, IsMonHom (v j)]
    (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    (emb : ∀ j, Additive Lˣ →+ schemePoints (S j) (Over.mk (fieldSpecMap K L)))
    (inj : ∀ j, Function.Injective (emb j))
    (hemb : ∀ j a, (emb j a).toMul = unitPoint K L Unit (fun _ => a) ≫ incl j)
    (i : (PairIndex I → Additive Lˣ) →+ schemePoints G₀ (Over.mk (fieldSpecMap K L)))
    (hi : ∀ j a, mapFieldPoints (v j) (i a) = emb j (a j))
    (Rstar : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (R₀ : schemePoints G₀ (Over.mk (𝟙 (Spec (.of K)))))
    (hR : markedGroundMap r₀ Rstar = R₀)
    (W : WeierstrassCurve.Affine K) [DecidableEq L]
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
        exp (Λ v / (N : ℂ)))
    {mult : ℕ} (cop : mult.Coprime N)
    (Q : schemePoints G (Over.mk (fieldSpecMap K M)))
    (div : N • Q = restrictPoints G (fieldPointArrow K M) (mult • Rstar))
    (root : ZMod N ≃+ killedBy N (Additive Mˣ))
    (hr : algebraMap M ℂ ((root 1).val.toMul : M) =
      Complex.exp (2 * Real.pi * Complex.I / (N:ℂ)))
    (lift : ∀ b, (basis b).1 = 0 → ∀ j,
      (mapFieldPoints (r₀ ≫ v j) b.val).toMul =
        unitPoint K M Unit (fun _ => (root ((basis b).2 j)).val) ≫ incl j)
    (ker : ∀ a j, identify (mapFieldPoints (u₀ ≫ Pi.π (fun _ : I => A.variety) j) (i a)) = 0)
    (model : ((M ≃ₐ[K] M) →* CoordinateAut (Col I (PairIndex I)) N) → Prop)
    (proof : model (columnProduct (columnLinear N _ Q div
      (fun g : M ≃ₐ[K] M => smul_extendPoints g (mult • Rstar)) basis) (pureRepresentation N β))) :
    let p := AddMonoidHom.pi (fun j => identify.toAddMonoidHom.comp
      (mapFieldPoints (L:=L) (u₀ ≫ Pi.π (fun _ : I => A.variety) j)))
    ∃ (Q₀ : schemePoints G₀ (Over.mk (fieldSpecMap K M)))
      (hQ₀ : N • Q₀ = restrictPoints G₀ (fieldPointArrow K M) R₀)
      (β₀ : killedBy N (A.pointsOver M) ≃+ ZMod N × ZMod N)
      (b : killedBy N (schemePoints G₀ (Over.mk (fieldSpecMap K M))) ≃+ TorsionCoords I N),
      (∀ z, (b z).1 = coordinateKilledBy N I
        (algebraicBettiBasis W L exp Λ hexp hinj exactness N (NeZero.ne N) ha)
        (torsionProjection N p (torsionProjection N (towerPoints K M L G₀) z))) ∧
      (∀ z w, torsionProjection N (towerPoints K M L G₀) z = torsionProjection N i w →
        (b z).2 = coordinateKilledBy N (PairIndex I) (canonicalBettiRoot L N (NeZero.ne N)) w) ∧
      model (columnProduct (scaledColumnLinear N _ Q₀ hQ₀
        (fun g : M ≃ₐ[K] M => smul_extendPoints g R₀) b (mult : ℤ)) (pureRepresentation N β₀)) := by
  intro p
  let e := AddEquiv.ofBijective _ (rankArchJointTorsion (F:=M) (N:=N) E u₀ r₀ vE joint)
  obtain ⟨Q₀,hQ₀,act⟩ := rankStopAction r₀ Rstar R₀ hR N cop Q div e (fun _ => rfl) basis
  have first := (rankStopBettiScheme E u₀ r₀ vE joint W exp Λ hexp hinj exactness N ha
    identify basis β hbase hβ).2
  refine ⟨Q₀,hQ₀,β,e.symm.trans basis,first,?_,?_⟩
  · refine rankStopRoot r₀ v incl emb inj hemb i hi basis e (fun _ => rfl) ?_ root hr lift
    intro z w hz
    rw [first,hz]
    have hzero : torsionProjection N p (torsionProjection N i w) = 0 := by
      apply Subtype.ext
      exact funext (ker w.val)
    rw [hzero,map_zero]
  · rw [← act]
    exact proof

#print axioms rankStopMilneModel
end Q484.HeightFull

