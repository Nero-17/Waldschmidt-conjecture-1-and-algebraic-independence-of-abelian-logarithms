import JMapSevenN7FullChartContractionRadius
import JPackSevenDoubleCompare

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open Q484.Main Q484.Geometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192

private theorem n7SeqSqueeze (x y : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∀ n, 0 ≤ x n ∧ x n ≤ y n ∧ c * y n ≤ x n) :
    Tendsto x atTop (𝓝 0) ↔ Tendsto y atTop (𝓝 0) := by
  constructor
  · intro hx
    have hu : Tendsto (fun n => x n / c) atTop (𝓝 0) := by
      simpa only [zero_div] using hx.div_const c
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => (h n).1.trans (h n).2.1)
      (fun n => (le_div_iff₀ hc).mpr ((mul_comm _ _).trans_le (h n).2.2))
  · intro hy
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hy
      (fun n => (h n).1) (fun n => (h n).2.1)

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

private theorem n7SeqCompare {R B : Type} [CommRing R] [CommRing B]
    [IsNoetherianRing R] (φ : R →+* B) (F : B →+* valuationSubring p L)
    (H : Ideal R) (J : Ideal B) (hs : H ≤ Ideal.comap φ J) :
    n7FullFactorRadius (F.comp φ) H ≤ n7_reduction_sup F J := by
  have eq : n7FullFactorRadius (F.comp φ) H = n7_reduction_sup (F.comp φ) H :=
    n7ReductionQuotientRadius _ _ (IsNoetherian.noetherian H)
  rw [eq,n7_reduction_normalized,n7_reduction_normalized]
  unfold n7_ideal_distance
  apply csSup_le
  · exact ⟨_,0,H.zero_mem,rfl⟩
  · rintro _ ⟨u,hu,rfl⟩
    apply le_csSup _ (show ‖(F (φ u) : L)‖ ∈ (fun x => ‖(F x : L)‖) '' (J : Set B)
      from ⟨φ u,hs hu,rfl⟩)
    refine ⟨1,?_⟩
    rintro _ ⟨x,_,rfl⟩
    exact (F x).property

theorem n7FullReductionSequence {K : Type} [Field K] [Algebra K L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    [Algebra K M] [IsScalarTower K M L] (π : n7_integer_ring M) (hirr : Irreducible π)
    (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (_hproj : f ≫ projection I K = A.variety.hom) (i j : I) :
    let S := {v : I → valuationSubring p L | ∃ (Q : A.pointsOver L)
      (h : inChart (Q.toMul.left ≫ f) j),
      ∀ k, (v k : L) = affineCoord (Q.toMul.left ≫ f) j h k}
    let T := {v : I → L | ∃ (Q : A.pointsOver L)
      (h : inChart (Q.toMul.left ≫ f) j),
      ∀ k, v k = affineCoord (Q.toMul.left ≫ f) j h k}
    let C := n7FullChartKernel ((valuationSubring p L).subtype.comp (n7_integer_map M)) T
    let O := n7_integer_ring M
    let D := integralChartIdeal S
    let c := ((Ideal.Quotient.mk D).comp MvPolynomial.C).comp (n7_integer_map M)
    let X := fun k : I => Ideal.Quotient.mk D (MvPolynomial.X k)
    let B := N7ChartRing c X
    let R := MvPolynomial I O ⧸ C
    let Z := fun k : I => Ideal.Quotient.mk C (MvPolynomial.X k)
    let H := JPGeoSatIdeal (algebraMap O R π) (Ideal.span (Set.range (fun _ : Unit => Z i)))
    ∃ (φ : R →+* B) (N : ℕ), Function.Surjective φ ∧
      φ.comp (Ideal.Quotient.mk C) = Ideal.Quotient.mk (RingHom.ker (n7_chart_map c X)) ∧
      ∀ (P : ℕ → A.pointsOver L) (hj : ∀ n, inChart ((P n).toMul.left ≫ f) j)
        (a : ℕ → I → valuationSubring p L) (ha : ∀ n, a n ∈ S),
        (∀ n k, (a n k : L) = affineCoord ((P n).toMul.left ≫ f) j (hj n) k) →
        let F := fun n => (chartEval (a n) D (integralChartIdeal_eval (ha n))).comp
          (n7_chart_inclusion c X)
        let G := fun n => (F n).comp φ
        let rC := fun n => n7FullFactorRadius (G n) H
        let rB := fun n => n7_dm_dist M π S i (a n) (ha n)
        (∀ n, (G n).comp (Ideal.Quotient.mk C) = n7_chart_map (n7_integer_map M) (a n) ∧
          rC n ≤ rB n ∧ ‖(n7_integer_map M π : L)‖ ^ N * rB n ≤ ‖(a n i : L)‖ ∧
          ‖(a n i : L)‖ ≤ rC n) ∧
        (Tendsto rC atTop (𝓝 0) ↔ Tendsto rB atTop (𝓝 0)) := by
  classical
  intro S T C O D c X B R Z H
  have sub : ∀ v ∈ S, (fun k => (v k : L)) ∈ T := by
    rintro v ⟨Q,h,e⟩
    exact ⟨Q,h,e⟩
  obtain ⟨_,φ,surj,mk,ev⟩ := n7FullChartMap (n7_integer_map M)
    (valuationSubring p L).subtype (fun _ _ h => Subtype.ext h) T S sub
  obtain ⟨N,uniform⟩ := n7_recovery014_chart (K := K) M π hirr S i j
  refine ⟨φ,N,surj,mk,?_⟩
  intro P hj a ha he F G rC rB
  let z := Ideal.Quotient.mk (RingHom.ker (n7_chart_map c X)) (MvPolynomial.X i)
  let J := JPGeoSatIdeal (algebraMap O B π) (Ideal.span (Set.range (fun _ : Unit => z)))
  have coeff : φ (algebraMap O R π) = algebraMap O B π :=
    DFunLike.congr_fun mk (MvPolynomial.C π)
  have varEq : φ (Z i) = z := DFunLike.congr_fun mk (MvPolynomial.X i)
  have sat : H ≤ Ideal.comap φ J := by
    have h := n7FullChartSat φ (algebraMap O R π) (Z i)
    rw [coeff,varEq] at h
    exact h
  letI : IsDiscreteValuationRing (n7_integer_ring M) := n7_integer_dvr M
  letI : IsNoetherianRing R := by
    change IsNoetherianRing (MvPolynomial I (n7_integer_ring M) ⧸ C)
    infer_instance
  obtain ⟨_,bounds⟩ := n7_recovery014_bounds p L (algebraMap O R π) (Z i)
  have low (n : ℕ) : ‖(a n i : L)‖ ≤ rC n := by
    have hz : G n (Z i) = a n i := by
      change F n (φ (Z i)) = a n i
      rw [varEq]
      exact (n7_chart_point_coefficient_coordinate M π hirr S (a n) (ha n) i).2.1
    have h : ‖(G n (Z i) : L)‖ ≤ n7_reduction_sup (G n) H := (bounds (G n)).1
    rw [hz] at h
    have rad : rC n = n7_reduction_sup (G n) H :=
      n7ReductionQuotientRadius (G n) H (IsNoetherian.noetherian H)
    exact h.trans_eq rad.symm
  have comp (n : ℕ) : rC n ≤ rB n := n7SeqCompare φ (F n) H J sat
  have upper (n : ℕ) : ‖(n7_integer_map M π : L)‖ ^ N * rB n ≤ ‖(a n i : L)‖ :=
    (uniform ((P n).toMul.left ≫ f) (hj n) (a n) (ha n) (he n)).2.1
  refine ⟨fun n => ⟨ev (a n) (ha n),comp n,upper n,low n⟩,?_⟩
  have pos := pow_pos (norm_pos_iff.mpr (n7_integer_small M π hirr).1) N
  exact n7SeqSqueeze rC rB pos fun n =>
    ⟨(norm_nonneg _).trans (low n),comp n,(upper n).trans (low n)⟩

#print axioms n7FullReductionSequence
end
end Q484.PackSeven
