import JMapSevenN7ReductionQuotientRadius

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open Q484.Main Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

/-- One saturation exponent works for all points and all ties for a maximal
coordinate. The radius uses the actual quotient map on this chart. -/
theorem n7UniformReductionRadius {K : Type} [Field K] [Algebra K L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    [Algebra K M] [IsScalarTower K M L] (π : n7_integer_ring M) (hirr : Irreducible π)
    (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (_hproj : f ≫ projection I K = A.variety.hom) (i : I) :
    let S := fun j : I => {v : I → valuationSubring p L | ∃ (Q : A.pointsOver L)
      (h : inChart (Q.toMul.left ≫ f) j),
      ∀ k, (v k : L) = affineCoord (Q.toMul.left ≫ f) j h k}
    ∃ N : ℕ, ∀ (P : A.pointsOver L) (x : I → L), Normalized (P.toMul.left ≫ f) x →
      ∀ j : I, ‖x j‖ = 1 →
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
      let r := sInf (insert (1 : ℝ) {ε : ℝ | ∃ hε : 0 < ε, ε ≤ 1 ∧
        let T := Q484.Local.reductionIdeal (valuationSubring p L) (fun b => b.property)
          (local_norm p L).2.1 ε hε
        ∃! g : B ⧸ J →+* (↥(valuationSubring p L) ⧸ T),
          g.comp (Ideal.Quotient.mk J) = (Ideal.Quotient.mk T).comp F})
      ‖x i‖ ≤ r ∧ ‖(n7_integer_map M π : L)‖ ^ N * r ≤ ‖x i‖ ∧
        (r = 0 ↔ ¬ inChart (P.toMul.left ≫ f) i) := by
  classical
  intro S
  have charts := fun j : I => n7_recovery014_chart (K := K) M π hirr (S j) i j
  let n := fun j => Classical.choose (charts j)
  refine ⟨Finset.univ.sup n, ?_⟩
  intro P x hx j hmax
  have hj := (hx.mem j).mp (norm_pos_iff.mp (show 0 < ‖x j‖ by rw [hmax]; exact zero_lt_one))
  have hn (k : I) : ‖affineCoord (P.toMul.left ≫ f) j hj k‖ = ‖x k‖ := by
    symm
    rw [hx.chart j hj k, norm_mul, hmax, one_mul]
  let a : I → valuationSubring p L := fun k =>
    ⟨affineCoord (P.toMul.left ≫ f) j hj k, (hn k).trans_le (hx.bound k)⟩
  have ha : a ∈ S j := ⟨P,hj,fun _ => rfl⟩
  refine ⟨hj,a,ha,fun _ => rfl,hn,?_⟩
  intro O D c X B z J F r
  letI : IsDiscreteValuationRing (n7_integer_ring M) := n7_integer_dvr M
  letI : IsNoetherianRing B := n7_chart_noetherian c X
  have hr : r = n7_reduction_sup F J := n7ReductionQuotientRadius F J (IsNoetherian.noetherian J)
  have h := Classical.choose_spec (charts j) (P.toMul.left ≫ f) hj a ha (fun _ => rfl)
  have lo : ‖x i‖ ≤ n7_reduction_sup F J := (hn i).symm.trans_le h.1
  rw [hr]
  refine ⟨lo, ?_, h.2.2⟩
  have hπ : ‖(n7_integer_map M π : L)‖ ≤ 1 := (n7_integer_map M π).property
  have hpow : ‖(n7_integer_map M π : L)‖ ^ Finset.univ.sup n ≤
      ‖(n7_integer_map M π : L)‖ ^ n j :=
    pow_le_pow_of_le_one (norm_nonneg _) hπ (Finset.le_sup (f := n) (Finset.mem_univ j))
  exact (mul_le_mul_of_nonneg_right hpow ((norm_nonneg _).trans lo)).trans
    (h.2.1.trans_eq (hn i))

#print axioms n7UniformReductionRadius
end
end Q484.PackSeven
