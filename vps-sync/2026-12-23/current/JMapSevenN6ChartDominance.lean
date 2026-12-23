import JMapSevenN6ChartFixedProjection
import Q484.Projection.ProjectiveChartEquiv
import Mathlib
open CategoryTheory AlgebraicGeometry TopologicalSpace Order Set
open scoped Classical ENat
namespace Q484.Projection
open ProjectiveChart
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.weightedGradedAlgebra

section
attribute [local instance] specializationOrder
private theorem n6dimPoints (X : Scheme) : topologicalKrullDim X = krullDim X :=
  krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))

private theorem n6dimCover (Y : Scheme) {ι : Type} (U : ι → Y.Opens)
    (cover : iSup U = ⊤) (g : ℕ)
    (hd : ∀ i, topologicalKrullDim (U i) ≤ g) : topologicalKrullDim Y ≤ g := by
  rw [n6dimPoints, krullDim_eq_iSup_coheight]
  apply iSup_le
  intro y
  have hy : y ∈ iSup U := by rw [cover]; trivial
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  let x : (U i).toScheme := ⟨y,hi⟩
  have he := coheight_eq_of_isOpenImmersion (x := x) (U i).ι
  have hh := hd i
  change topologicalKrullDim (U i).toScheme ≤ g at hh
  rw [n6dimPoints] at hh
  exact (WithBot.coe_le_coe.mpr he.le).trans ((coheight_le_krullDim x).trans hh)

private theorem n6finiteDominant {X Y : Scheme} [Nonempty X] [IrreducibleSpace Y]
    (π : X ⟶ Y) [IsFinite π] (g : ℕ) (hx : topologicalKrullDim X = g)
    (hy : topologicalKrullDim Y ≤ g) : IsDominant π := by
  rw [isDominant_iff, denseRange_iff_closure_range]
  by_contra hn
  have mono : StrictMono (fun x : X => π x) := by
    intro x y h
    have hs : y ⤳ x := h.le
    have hm : π y ⤳ π x := hs.map π.continuous
    refine lt_of_le_of_ne hm ?_
    intro he
    exact h.ne ((π.isDiscrete_preimage_singleton (π y)).eq_of_specializes hs rfl he).symm
  have sm : StrictMono (WithTop.recTopCoe (genericPoint Y) (fun x : X => π x)) := by
    apply WithTop.strictMono_iff.mpr
    exact ⟨mono,fun x => QuasiSober.val_lt_genericPoint_of_closure_ne_univ hn
      ⟨π x, x, rfl⟩⟩
  have bad := krullDim_le_of_strictMono _ sm
  rw [krullDim_WithTop, ← n6dimPoints, ← n6dimPoints, hx] at bad
  have impossible := bad.trans hy
  have hlt := WithBot.coe_lt_coe.mpr (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self g))
  simp only [Nat.cast_succ, WithBot.coe_add, WithBot.coe_natCast, WithBot.coe_one] at hlt
  exact hlt.not_ge impossible
end

theorem n6ChartDominance {K : Type} [Field K] {g : ℕ} {X : Scheme} [Nonempty X]
    (π : X ⟶ space (Option (Fin g)) K) [IsFinite π] (hx : topologicalKrullDim X = g) :
    IsDominant π ∧ AlgebraicGeometry.IsReduced (space (Option (Fin g)) K) := by
  let Y := space (Option (Fin g)) K
  haveI : IrreducibleSpace Y := by
    let y : ProjectiveSpectrum (grading (Option (Fin g)) K) := π (Classical.arbitrary X)
    let z : ProjectiveSpectrum (grading (Option (Fin g)) K) :=
      ⟨⊥, by change (⊥ : Ideal (MvPolynomial (Option (Fin g)) K)).IsPrime; infer_instance,
        fun h => y.not_irrelevant_le (h.trans bot_le)⟩
    have he : closure ({z} : Set (ProjectiveSpectrum (grading (Option (Fin g)) K))) = univ := by
      apply Set.eq_univ_of_forall
      intro w
      exact (ProjectiveSpectrum.le_iff_mem_closure _ z w).mp
        ((ProjectiveSpectrum.as_ideal_le_as_ideal _ z w).mp bot_le)
    apply (irreducibleSpace_def _).mpr
    change IsIrreducible (Set.univ : Set (ProjectiveSpectrum (grading (Option (Fin g)) K)))
    rw [← he]
    exact (isIrreducible_singleton (x := z)).closure
  constructor
  · apply n6finiteDominant π g hx
    apply n6dimCover Y (U K) (ProjectiveChart.cover _ K)
    intro i
    rw [IsHomeomorph.topologicalKrullDim_eq _ (affine_U K i).isoSpec.hom.homeomorph.isHomeomorph]
    change topologicalKrullDim (PrimeSpectrum Γ(Y, U K i)) ≤ g
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      ← ringKrullDim_eq_of_ringEquiv (chartEquiv K i)]
    unfold poly
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field,zero_add,Nat.card_eq_fintype_card]
    simp [Fintype.card_subtype_compl]
  · apply (AlgebraicGeometry.IsReduced.iff_of_openCover Y
      (Y.openCoverOfIsOpenCover (U K) (ProjectiveChart.cover _ K))).mpr
    intro i
    haveI : _root_.IsReduced Γ(Y, U K i) :=
      isReduced_of_injective (chartEquiv K i).symm.toRingHom (chartEquiv K i).symm.injective
    exact isReduced_of_isOpenImmersion (affine_U K i).isoSpec.hom
#print axioms n6ChartDominance
end Q484.Projection
