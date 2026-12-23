import JMapSevenN9FWAbelianSpecialization
import Q484.Geometry.OrbitDense
import Q484.Geometry.AbelianTopology
import Q484.Curve.StollScheme

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 8192

variable {L : Type} [Field L] [IsAlgClosed L]

private theorem n9AvoidFiniteFibre (B : AbelianVariety L) (N : ℕ)
    (hf : IsFinite (B.multiplication N).left) (W : Set B.variety.left)
    (hw : IsClosed W) (hd : 0 < topologicalKrullDim W)
    (b : fieldSource L ⟶ B.variety) :
    ∃ x : fieldSource L ⟶ B.variety, pointSupport B.variety x ∈ W ∧ x ^ N ≠ b ^ N := by
  let f := (B.multiplication N).left
  haveI : IsFinite f := hf
  let y := pointSupport B.variety (b ^ N)
  let S := (f ⁻¹' {y}) ∩ closedPoints B.variety.left
  have fin : S.Finite := (f.finite_preimage_singleton y).subset Set.inter_subset_left
  have cs : IsClosed S := by
    have eq : S = ⋃ x ∈ S, ({x} : Set B.variety.left) := by ext; simp
    rw [eq]
    exact fin.isClosed_biUnion (fun _ hx => hx.2)
  let I := vanishingIdeal (X := B.variety.left) ⟨W,hw⟩
  let Z := Over.mk (I.subschemeι ≫ B.variety.hom)
  let j : Z ⟶ B.variety := Over.homMk I.subschemeι rfl
  haveI : LocallyOfFiniteType Z.hom := by
    change LocallyOfFiniteType (I.subschemeι ≫ B.variety.hom)
    infer_instance
  have hr : Set.range j.left = W := I.range_subschemeι
  by_contra! bad
  have sub : W ⊆ S := by
    rw [← hr]
    rintro _ ⟨z,rfl⟩
    change z ∈ j.left ⁻¹' S
    refine closure_minimal ?_ (cs.preimage j.left.continuous) (denseRange_pointSupport Z z)
    rintro _ ⟨t,rfl⟩
    let x := t ≫ j
    have hx : pointSupport B.variety x ∈ W := by
      rw [← hr]
      exact ⟨pointSupport Z t,rfl⟩
    change pointSupport B.variety x ∈ S
    refine ⟨?_,?_⟩
    · have hm : x ≫ B.multiplication N = b ^ N := by
        have h := B.multiplication_apply (N : ℤ) (T := fieldSource L) (Additive.ofMul x)
        rw [natCast_zsmul] at h
        exact h.trans (bad x hx)
      exact congrArg (pointSupport B.variety) hm
    · rw [← Q484.Curve.stoll_support_range B.variety]
      exact Set.mem_range_self x
  haveI : DiscreteTopology W :=
    ((fin.subset sub).isDiscrete_of_subset_closedPoints (fun _ hx => (sub hx).2)).to_subtype
  exact hd.not_ge (topologicalKrullDim_zero_of_discreteTopology W)

variable {K : Type} [Field K] [NumberField K] [CharZero L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)

theorem n9_positive_dimensional_avoidance (N : ℕ) (_hN : 0 < N)
    (milne : IsFinite ((n9FWActualAbelian A s k).multiplication N).left)
    (W : Set (fwBase A s k)) (hw : IsClosed W) (hd : 0 < topologicalKrullDim W)
    (b : Fin k → (Over.mk s ⟶ A.variety)) :
    ∃ u : Fin k → (Over.mk s ⟶ A.variety), fwEval A s k u ∈ W ∧
      ∃ i, (u i)^N ≠ (b i)^N := by
  letI : GrpObj (fwRepresentedBase A s k) := fwRepresentedGroup A s k
  letI : IsCommMonObj (fwRepresentedBase A s k) := fwRepresentedComm A s k
  let e := (fwPointEquiv A s k).symm.trans (fwProductEquiv A s k)
  obtain ⟨x,hx,hn⟩ := n9AvoidFiniteFibre (n9FWActualAbelian A s k) N milne W hw hd
    (fwPointEquiv A s k (Pi.lift b))
  let u := e x
  have hu : fwPointEquiv A s k (Pi.lift u) = x := e.symm_apply_apply x
  refine ⟨u,?_,?_⟩
  · unfold fwEval
    rw [hu]
    exact hx
  · by_contra! same
    have pow := (fwPowerActual A s k).2.2.2.2
    have eq := (fwProductPow_iff A s k N u b).mpr same
    have h := (pow N (Pi.lift u)).trans
      ((congrArg (fwPointEquiv A s k) eq).trans (pow N (Pi.lift b)).symm)
    rw [hu] at h
    exact hn h

#print axioms n9_positive_dimensional_avoidance
end Q484.Local
