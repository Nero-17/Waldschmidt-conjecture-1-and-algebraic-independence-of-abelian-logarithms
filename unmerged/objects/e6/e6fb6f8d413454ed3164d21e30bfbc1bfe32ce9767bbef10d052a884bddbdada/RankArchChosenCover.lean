import Q484.HeightFull.ActionMilneModel
import Q484.HeightFull.ActionFieldCover
import Q484.HeightFull.VectorOpenPoint
import Q484.Geometry.FieldTopology
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 1300000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]
  {C : AbelianVariety K} {A : Type} [AddCommGroup A]
  (identify : C.pointsOver L ≃+ A) (r : C.pointsOver ℂ)

noncomputable def rankArchChosenBad : Set A :=
  (fun a => restrictPoints C.variety (fieldTowerArrow K L ℂ) (identify.symm a)) ⁻¹'
    ({0,r,-r} : Set (C.pointsOver ℂ))

theorem rankArchChosenFin : (rankArchChosenBad identify r).Finite := by
  have ep : Epi (fieldTowerArrow K L ℂ).left := fieldSpecMap_epi L ℂ
  have hi := (restrictPoints_injective C.variety (fieldTowerArrow K L ℂ)).comp identify.symm.injective
  exact (Set.finite_insert _ (Set.finite_insert _ (Set.finite_singleton _))).preimage hi.injOn

theorem rankArchChosenAvoid (a : A) (ha : a ∉ rankArchChosenBad identify r) :
    let x := restrictPoints C.variety (fieldTowerArrow K L ℂ) (identify.symm a)
    x ≠ 0 ∧ x ≠ r ∧ x ≠ -r := by
  simpa only [rankArchChosenBad,Set.mem_preimage,Set.mem_insert_iff,Set.mem_singleton_iff,
    not_or] using ha

variable {T : Over (Spec (.of K))} [GrpObj T] [IsCommMonObj T]
  {π : T ⟶ C.variety} [IsMonHom π] [GrpObj (Q484.Mixed.schemeTorus K Unit)]
  {e : C.variety.left ⟶ space (Fin 3) K}
theorem rankArchChosenCover {r : C.pointsOver ℂ} (m : ActionMilneModel π e r)
    (a : A) (ha : a ∉ rankArchChosenBad identify r) :
    ∃ u : Over.mk (fieldSpecMap K L) ⟶ vectorOpen C m.Uₐ,
      identify (Additive.ofMul (u ≫ vectorOpenMap C m.Uₐ)) = a := by
  obtain ⟨h₀,_,hn⟩ := rankArchChosenAvoid identify r a ha
  have h := m.cover _ h₀ (mt eq_neg_of_add_eq_zero_left hn)
  have hm : (identify.symm a).toMul.left (⊥ : PrimeSpectrum L) ∈ m.Uₐ := by
    change (identify.symm a).toMul.left ((fieldTowerArrow K L ℂ).left (⊥ : PrimeSpectrum ℂ)) ∈ m.Uₐ at h
    rwa [Subsingleton.elim (α := PrimeSpectrum L) ((fieldTowerArrow K L ℂ).left (⊥ : PrimeSpectrum ℂ)) ⊥] at h
  refine ⟨vectorOpenPoint C m.Uₐ (identify.symm a) hm,?_⟩
  rw [vectorOpenPoint_fac]
  exact identify.apply_symm_apply a

#print axioms rankArchChosenFin
#print axioms rankArchChosenCover
end Q484.HeightFull
