import JMapSevenN7FullChartContractionRadius
import JMapSevenN7FullOverlapMap
import JMapSevenN7OverlapEvaluation
import JMapSevenN7SaturatedOverlapBound

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open Q484.Main Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 8192

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
theorem n7FullOverlapRadius {K : Type} [Field K] [Algebra K L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    [Algebra K M] [IsScalarTower K M L] (π : n7_integer_ring M) (hirr : Irreducible π)
    (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hproj : f ≫ projection I K = A.variety.hom) (i : I) :
    let S := fun j : I => {v : I → valuationSubring p L | ∃ (Q : A.pointsOver L)
      (h : inChart (Q.toMul.left ≫ f) j),
      ∀ k, (v k : L) = affineCoord (Q.toMul.left ≫ f) j h k}
    let T := fun j : I => {v : I → L | ∃ (Q : A.pointsOver L)
      (h : inChart (Q.toMul.left ≫ f) j),
      ∀ k, v k = affineCoord (Q.toMul.left ≫ f) j h k}
    let C := fun j => n7FullChartKernel
      ((valuationSubring p L).subtype.comp (n7_integer_map M)) (T j)
    ∃ N : ℕ, ∀ (P : A.pointsOver L) (x : I → L), Normalized (P.toMul.left ≫ f) x →
      let R := fun j => MvPolynomial I (n7_integer_ring M) ⧸ C j
      let Z := fun j k => Ideal.Quotient.mk (C j) (MvPolynomial.X k)
      let H := fun j => JPGeoSatIdeal (algebraMap (n7_integer_ring M) (R j) π)
        (Ideal.span (Set.range (fun _ : Unit => Z j i)))
      let data := fun j (G : R j →+* valuationSubring p L) =>
        ∃ (hj : inChart (P.toMul.left ≫ f) j) (a : I → valuationSubring p L) (ha : a ∈ S j),
        (∀ k, (a k : L) = affineCoord (P.toMul.left ≫ f) j hj k) ∧
        (∀ k, ‖(a k : L)‖ = ‖x k‖) ∧
        let O := n7_integer_ring M
        let D := integralChartIdeal (S j)
        let c := ((Ideal.Quotient.mk D).comp MvPolynomial.C).comp (n7_integer_map M)
        let X := fun t : I => Ideal.Quotient.mk D (MvPolynomial.X t)
        let B := N7ChartRing c X
        let z := Ideal.Quotient.mk (RingHom.ker (n7_chart_map c X)) (MvPolynomial.X i)
        let J := JPGeoSatIdeal (algebraMap O B π) (Ideal.span (Set.range (fun _ : Unit => z)))
        let F := (chartEval a D (integralChartIdeal_eval ha)).comp (n7_chart_inclusion c X)
        let R := MvPolynomial I O ⧸ C j
        let u := Ideal.Quotient.mk (C j) (MvPolynomial.X i)
        let H := JPGeoSatIdeal (algebraMap O R π) (Ideal.span (Set.range (fun _ : Unit => u)))
        C j ≤ RingHom.ker (n7_chart_map c X) ∧
        ∃ φ : R →+* B, Function.Surjective φ ∧
          φ.comp (Ideal.Quotient.mk (C j)) = Ideal.Quotient.mk (RingHom.ker (n7_chart_map c X)) ∧
          φ (algebraMap O R π) = algebraMap O B π ∧ φ u = z ∧ H ≤ Ideal.comap φ J ∧
          G = F.comp φ ∧
          G.comp (Ideal.Quotient.mk (C j)) = n7_chart_map (n7_integer_map M) a ∧
          let rC := n7FullFactorRadius G H
          let rB := n7FullFactorRadius F J
          ‖x i‖ ≤ rC ∧ rC ≤ rB ∧ ‖(n7_integer_map M π : L)‖ ^ N * rC ≤ ‖x i‖
      ∀ j r : I, ‖x j‖ = 1 → ‖x r‖ = 1 →
        ∃ (G : R j →+* valuationSubring p L) (G' : R r →+* valuationSubring p L),
          data j G ∧ data r G' ∧ n7FullFactorRadius G (H j) = n7FullFactorRadius G' (H r) := by
  classical
  intro S T C
  obtain ⟨N,uniform⟩ := n7FullChartContractionRadius M π hirr A f hproj i
  refine ⟨N,?_⟩
  intro P x hx R Z H data
  have single (j : I) (hm : ‖x j‖ = 1) :
      ∃ G : R j →+* valuationSubring p L, data j G := by
    obtain ⟨hj,a,ha,coord,norms,le,φ,surj,mk,coeff,varEq,sat,ev,bounds⟩ :=
      uniform P x hx j hm
    let D := integralChartIdeal (S j)
    let c := ((Ideal.Quotient.mk D).comp MvPolynomial.C).comp (n7_integer_map M)
    let X := fun t : I => Ideal.Quotient.mk D (MvPolynomial.X t)
    let F := (chartEval a D (integralChartIdeal_eval ha)).comp (n7_chart_inclusion c X)
    refine ⟨F.comp φ,?_⟩
    unfold data
    exact ⟨hj,a,ha,coord,norms,le,φ,surj,mk,coeff,varEq,sat,rfl,ev,bounds⟩
  have rad (j : I) (G : R j →+* valuationSubring p L) :
      n7FullFactorRadius G (H j) = n7_reduction_sup G (H j) := by
    letI : IsDiscreteValuationRing (n7_integer_ring M) := n7_integer_dvr M
    letI : IsNoetherianRing (R j) := by
      change IsNoetherianRing (MvPolynomial I (n7_integer_ring M) ⧸ C j)
      infer_instance
    exact n7ReductionQuotientRadius G (H j) (IsNoetherian.noetherian (H j))
  have compareCharts (j r : I) (G : R j →+* valuationSubring p L)
      (G' : R r →+* valuationSubring p L) (dj : data j G) (dr : data r G') :
      n7FullFactorRadius G' (H r) ≤ n7FullFactorRadius G (H j) := by
    unfold data at dj dr
    obtain ⟨hj,a,_,ha,_,_,_,_,_,_,_,_,_,ej,_⟩ := dj
    obtain ⟨hr,b,_,hb,_,_,_,_,_,_,_,_,_,er,_⟩ := dr
    obtain ⟨u,θ,hu,hz,hc,hπ⟩ := n7FullOverlapMap M π A f hproj j r
    obtain ⟨hn,g,hg,_⟩ := n7OverlapEvaluation (n7_integer_map M)
      (P.toMul.left ≫ f) j r hj hr a b ha hb (C j) (C r) G G' ej er u θ hu hz hc
    rw [rad r G',rad j G]
    exact (n7_saturated_overlap_bound (algebraMap (n7_integer_ring M) (R j) π)
      (Z j i) (Z j r) (algebraMap (n7_integer_ring M) (R r) π) (Z r i)
      u θ G G' g hu hπ (hz i) hg.1 hg.2 hn).2.2
  intro j r hj hr
  obtain ⟨G,dj⟩ := single j hj
  obtain ⟨G',dr⟩ := single r hr
  exact ⟨G,G',dj,dr,le_antisymm (compareCharts r j G' G dr dj) (compareCharts j r G G' dj dr)⟩

#print axioms n7FullOverlapRadius
end
end Q484.PackSeven
