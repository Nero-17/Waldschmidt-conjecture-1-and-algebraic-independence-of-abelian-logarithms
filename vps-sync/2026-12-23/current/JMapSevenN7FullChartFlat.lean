import JMapSevenN7FullChartContractionRadius
import JPackSevenGenericFiber

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open Q484.Main Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

/-- State the two flatness assertions with a single fixed algebra structure. -/
abbrev n7FullFlatConclusion (O R : Type) [CommRing O] [CommRing R] [Algebra O R]
    (π : O) (z : R) : Prop :=
  let t := algebraMap O R π
  let J := Ideal.span (Set.range (fun _ : Unit => z))
  let H := JPGeoSatIdeal t J
  let loc := algebraMap R (Localization.Away t)
  Module.Flat O R ∧ Module.Flat O (R ⧸ H) ∧
    Ideal.map loc H = Ideal.map loc J ∧ JPGeoSatIdeal t H = H

private theorem fullKernelFlat {O I L : Type} [CommRing O] [IsDedekindDomain O]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L]
    (baseMap : O →+* L) (inj : Function.Injective baseMap)
    (T : Set (I → L)) :
    Module.Flat O (MvPolynomial I O ⧸ n7FullChartKernel baseMap T) := by
  let D := integralChartIdeal T
  let c := ((Ideal.Quotient.mk D).comp MvPolynomial.C).comp baseMap
  let X := fun k : I => Ideal.Quotient.mk D (MvPolynomial.X k)
  have eq : n7FullChartKernel baseMap T = RingHom.ker (n7_chart_map c X) := by
    apply le_antisymm
    · exact (n7FullChartMap baseMap (RingHom.id L) Function.injective_id T T
        (fun _ h => h)).1
    intro q hq
    change n7_chart_map c X q = 0 at hq
    unfold n7FullChartKernel
    apply Ideal.mem_iInf.mpr
    intro v
    let e := chartEval v.val D (integralChartIdeal_eval v.property)
    have ev : e.comp (n7_chart_map c X) = n7_chart_map baseMap v.val := by
      apply MvPolynomial.ringHom_ext
      · intro b
        simp [n7_chart_map,c,e,chartEval_C]
      · intro k
        simp [n7_chart_map,X,e,chartEval_X]
    apply RingHom.mem_ker.mpr
    rw [← ev,RingHom.comp_apply,hq,map_zero]
  rw [eq]
  exact n7_chart_flat baseMap inj T

private theorem fullModelAt {O I L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L]
    (baseMap : O →+* L) (inj : Function.Injective baseMap)
    (T : Set (I → L)) (π : O) (hirr : Irreducible π) (i : I) :
    let C := n7FullChartKernel baseMap T
    n7FullFlatConclusion O (MvPolynomial I O ⧸ C) π (Ideal.Quotient.mk C (MvPolynomial.X i)) := by
  intro C
  have fac : ∀ b : O, b ≠ 0 → ∃ u : Oˣ, ∃ n : ℕ, b = (u : O) * π ^ n := by
    intro b hb
    obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hirr
    exact ⟨u,n,hu⟩
  exact ⟨fullKernelFlat baseMap inj T,
    n7_hyperplane_model (O := O) (R := MvPolynomial I O ⧸ C)
      π (Ideal.Quotient.mk C (MvPolynomial.X i)) fac⟩

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

theorem n7FullChartFlat {K : Type} [Field K] [Algebra K L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    [Algebra K M] [IsScalarTower K M L] (π : n7_integer_ring M) (hirr : Irreducible π)
    (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (_hproj : f ≫ projection I K = A.variety.hom) (j i : I) :
    let O := n7_integer_ring M
    let coeffMap := (valuationSubring p L).subtype.comp (n7_integer_map M)
    let T := fun r : I => {v : I → L | ∃ (Q : A.pointsOver L)
      (h : inChart (Q.toMul.left ≫ f) r),
      ∀ k, v k = affineCoord (Q.toMul.left ≫ f) r h k}
    let C := fun r => n7FullChartKernel coeffMap (T r)
    let R := fun r => MvPolynomial I O ⧸ C r
    let z := fun r k => Ideal.Quotient.mk (C r) (MvPolynomial.X k)
    n7FullFlatConclusion O (R j) π (z j i) := by
  intro O coeffMap T C R z
  letI : IsDiscreteValuationRing (n7_integer_ring M) := n7_integer_dvr M
  have inj : Function.Injective coeffMap := by
    intro a b h
    exact Subtype.ext (Subtype.ext h)
  exact fullModelAt (O := ↥(n7_integer_ring M)) (I := I) (L := L)
    coeffMap inj (T j) π hirr i

#print axioms n7FullFlatConclusion
#print axioms n7FullChartFlat
end
end Q484.PackSeven
