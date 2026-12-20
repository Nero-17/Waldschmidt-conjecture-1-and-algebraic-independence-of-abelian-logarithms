import Q484.HeightFull.RankStopSectionSubgroup
import Q484.HeightFull.RankStopTowerFixed
import Q484.Height.PureTorsion
import Q484.HeightFull.RankStopBetti
namespace Q484.HeightFull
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

variable (k : Fin E.degree) (σ : F →ₐ[L] ℂ)
include data σ in
theorem rankStopSectionGroupData (deg : E.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    {I G : Type} [LinearOrder I] [AddCommGroup G] [DistribMulAction (F ≃ₐ[L] F) G]
    [CharZero F] (N : ℕ) [NeZero N] (Q R : G) (hQ : N • Q = R)
    (fixed : ∀ g : F ≃ₐ[L] F, g • R = R)
    (π : I → G →+ A.pointsOver F) (eq : ∀ (g : F ≃ₐ[L] F) i z, π i (g • z) = g • π i z)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    (β : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N)
    (row : ∀ z, (basis z).1 = coordinateKilledBy N I β (torsionProjection N (AddMonoidHom.pi π) z))
    (free : ∀ i (m : ℤ), m • π i R = 0 → m = 0) (b : I → L) :
    let U := AddSubgroup.zmultiples Q ⊔ killedBy N G
    letI := rankStopSectionAction N Q (fun g : F ≃ₐ[L] F => by rw [hQ,fixed])
    let cQ : U := ⟨Q,le_sup_left (a:=AddSubgroup.zmultiples Q) (b:=killedBy N G)
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨1,one_smul ℤ Q⟩)⟩
    let cR := N • cQ
    let base := fun i => (π i).comp U.subtype
    let tors := (rankStopSectionTorsion N Q).trans basis
    ∀ h : I → U →+ E.ambientPoints F,
    (∀ i x, E.project _ (h i x) = π i x.val) →
    (∀ i, rankArchTorusSectionBeta E e s c k (h i cR) = algebraMap L F (b i)) →
    let pv := AddMonoidHom.pi h
    (∀ (z : killedBy N U) i, base i z.val = (β.symm ((tors z).1 i)).val) ∧
    (∀ (g : F ≃ₐ[L] F) z i, pv (g • z) i = g • pv z i) ∧
    (∀ i z, base i z = E.project _ (pv z i)) ∧
    (∀ (g : F ≃ₐ[L] F) z, (g • z : U).val = g • z.val) ∧
    cR.val = R := by
  letI := rankStopSectionAction N Q (fun g : F ≃ₐ[L] F => by rw [hQ,fixed])
  intro U cQ cR base tors h proj beta pv
  have hr : cR.val = R := hQ
  have hf (g : F ≃ₐ[L] F) := rankStopTowerFixedFamily E e s c g₂ data k σ deg hc hs U R cR hr
    π h b proj beta free g (fun i => by rw [← eq,fixed])
  refine ⟨?_,?_,fun i z => (proj i z).symm,fun _ _ => rfl,hr⟩
  · intro z i
    have hz := congrArg (coordinateKilledBy N I β).symm (row (rankStopSectionTorsion N Q z))
    rw [AddEquiv.symm_apply_apply] at hz
    exact congrArg (fun a : killedBy N (I → A.pointsOver F) => a.val i) hz.symm
  · intro g z i
    exact rankStopSectionEquivariant N Q E (NeZero.pos N) (fun g => by rw [hQ,fixed])
      (π i) (fun g => eq g i) (h i) (proj i) cR rfl (fun g => hf g i) g z
#print axioms rankStopSectionGroupData
end
end Q484.HeightFull

