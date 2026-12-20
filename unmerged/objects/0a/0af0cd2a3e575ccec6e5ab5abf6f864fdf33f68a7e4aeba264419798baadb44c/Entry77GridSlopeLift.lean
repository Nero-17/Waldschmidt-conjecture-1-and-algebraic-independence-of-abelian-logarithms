import Q484.Katz.Entry77GridBasis
import Q484.HeightComplex.RankArchDiskBetti
namespace Q484.Katz
open Q484.HeightFull Q484.Crystal Q484.CrystalFull 
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Height Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
noncomputable section
variable {L F : Type} [Field L] [NumberField L] [Algebra L ℂ] [Field F] [Algebra L F]
    {A : AbelianVariety L} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (c g₂ : L) (data : MarkedArchClassical E e s c g₂)
    {N : ℕ} [NeZero N] (τ : F →ₐ[L] ℂ)

variable (k : Fin E.degree)

variable {K R : Type} [Field K] [DecidableEq K] [CharZero K] [Field R] [DecidableEq R]

theorem entry77GridSlopeLift [CharZero F] [DecidableEq F]
    (W : WeierstrassCurve.Affine F) (aff : A.pointsOver F ≃+ W.Point)
    (card : Nat.card (killedBy N W.Point) = N^2) (inj : Function.Injective data.Λ) :
    ∃ β : killedBy N (E.ambientPoints F) ≃+ (Fin 2 → ZMod N),
      ∀ a : ℤ × ℤ, chosenTowerIncl E τ N (β.symm ![(a.1 : ZMod N),(a.2 : ZMod N)]) =
        data.expV ((N : ℚ)⁻¹ • (data.Λ a,data.quasi a)) := by
  let Λ := data.Λ.prod data.quasi
  have hi : Function.Injective Λ := fun _ _ h => inj (congrArg Prod.fst h)
  have ker : ∀ x, data.expV x = 0 ↔ ∃ a, Λ a = x := by
    rintro ⟨z,t⟩
    constructor
    · intro h
      obtain ⟨a,ha⟩ := (data.exactness z).mp (data.proj _ _ h)
      have hz := data.periodV a
      rw [ha] at hz
      have ht : data.quasi a - t = 0 := data.vertical _ (by
        rw [show ((0:ℂ),data.quasi a - t) = (z,data.quasi a) - (z,t) by simp,map_sub,hz,h,sub_zero])
      exact ⟨a,Prod.ext ha (sub_eq_zero.mp ht)⟩
    · rintro ⟨a,h⟩
      rw [← h]
      exact data.periodV a
  let b := periodBasis data.expV Λ data.lift hi ker N (NeZero.ne N)
  letI : Algebra F ℂ := τ.toRingHom.toAlgebra
  have : Epi (changeArrow τ).left := fieldSpecMap_epi F ℂ
  let m := restrictPoints E.total (changeArrow τ)
  have hm : Function.Injective m := restrictPoints_injective E.total (changeArrow τ)
  have ha := (Nat.card_congr (rankArchDiskProj E e W aff N).toEquiv).trans card
  let l := complexTorsionEquiv N (NeZero.ne N) m hm ha
    (complexTorsion_card_of_basis N b (NeZero.ne N))
  refine ⟨(l.trans b).trans (entry77GridPair N).symm,fun a => ?_⟩
  have hv : b (periodProjection data.expV Λ ker N (NeZero.ne N) a) =
      ((a.1 : ZMod N),(a.2 : ZMod N)) := bettiBasis_apply _ _ _ _ _
  change m (l.symm (b.symm ((a.1 : ZMod N),(a.2 : ZMod N)))).val = _
  rw [← hv,AddEquiv.symm_apply_apply]
  exact complexTorsionEquiv_symm N (NeZero.ne N) m hm ha
    (complexTorsion_card_of_basis N b (NeZero.ne N)) _
#print axioms entry77GridSlopeLift
end
end Q484.Katz
