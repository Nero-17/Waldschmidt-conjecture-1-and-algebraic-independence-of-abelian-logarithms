import JMapSevenN7FullReductionSequence
import JMapSevenN7ReductionSchemeRadius

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open Q484.Main Q484.Geometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192

private theorem n7PrecisionTest (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n)
    {q : ℝ} (hq : 0 < q) (hlt : q < 1) (P : ℕ → ℕ → Prop)
    (test : ∀ m n, P m n ↔ x n < q ^ m) :
    Tendsto x atTop (𝓝 0) ↔ ∀ m : ℕ, 1 ≤ m → ∀ᶠ n in atTop, P m n := by
  constructor
  · intro h m _
    exact (h.eventually (gt_mem_nhds (pow_pos hq m))).mono fun n hn => (test m n).mpr hn
  · intro h
    apply tendsto_order.2
    constructor
    · intro a ha
      exact Eventually.of_forall fun n => ha.trans_le (hx n)
    · intro b hb
      have lim := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hlt
      obtain ⟨m,hm,hm'⟩ := ((eventually_ge_atTop (1 : ℕ)).and
        (lim.eventually (gt_mem_nhds hb))).exists
      exact (h m hm).mono fun n hn => ((test m n).mp hn).trans hm'

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

theorem n7FullSchemeSequence {K : Type} [Field K] [Algebra K L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    [Algebra K M] [IsScalarTower K M L] (π : n7_integer_ring M) (hirr : Irreducible π)
    (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hproj : f ≫ projection I K = A.variety.hom) (i j : I) :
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
    let ρ := ‖(n7_integer_map M π : L)‖
    let E := fun m : ℕ => Q484.Local.reductionIdeal (valuationSubring p L)
      (fun a => a.property) (local_norm p L).2.1 (ρ ^ m)
      (pow_pos (norm_pos_iff.mpr (n7_integer_small M π hirr).1) m)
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
          (G n).comp (algebraMap O R) = n7_integer_map M ∧
          rC n ≤ rB n ∧ ρ ^ N * rB n ≤ ‖(a n i : L)‖ ∧ ‖(a n i : L)‖ ≤ rC n) ∧
        (Tendsto rB atTop (𝓝 0) ↔ Tendsto rC atTop (𝓝 0)) ∧
        (Tendsto rC atTop (𝓝 0) ↔ ∀ m : ℕ, 1 ≤ m → ∀ᶠ n in atTop,
          N7SchemeLift H ((Ideal.Quotient.mk (E m)).comp (G n))
            ((Ideal.Quotient.mk (E m)).comp (n7_integer_map M))) := by
  classical
  intro S T C O D c X B R Z H ρ E
  obtain ⟨φ,N,surj,mk,allSeq⟩ := n7FullReductionSequence M π hirr A f hproj i j
  refine ⟨φ,N,surj,mk,?_⟩
  intro P hj a ha he F G rC rB
  obtain ⟨bounds,equiv⟩ := allSeq P hj a ha he
  have base (n : ℕ) : (G n).comp (algebraMap O R) = n7_integer_map M := by
    apply RingHom.ext
    intro b
    have ev := DFunLike.congr_fun (bounds n).1 (MvPolynomial.C b)
    exact ev.trans (show n7_chart_map (n7_integer_map M) (a n) (MvPolynomial.C b) =
        n7_integer_map M b by simp [n7_chart_map])
  refine ⟨fun n => ⟨(bounds n).1,base n,(bounds n).2⟩,equiv.symm,?_⟩
  letI : IsDiscreteValuationRing (n7_integer_ring M) := n7_integer_dvr M
  letI : IsNoetherianRing R := by
    change IsNoetherianRing (MvPolynomial I (n7_integer_ring M) ⧸ C)
    infer_instance
  have fg : H.FG := IsNoetherian.noetherian H
  have pos : 0 < ρ := norm_pos_iff.mpr (n7_integer_small M π hirr).1
  have nonneg (n : ℕ) : 0 ≤ rC n := (norm_nonneg _).trans (bounds n).2.2.2
  refine n7PrecisionTest rC nonneg pos (n7_integer_small M π hirr).2
    (fun m n => N7SchemeLift H ((Ideal.Quotient.mk (E m)).comp (G n))
      ((Ideal.Quotient.mk (E m)).comp (n7_integer_map M))) ?_
  intro m n
  have rad : rC n = n7_reduction_sup (G n) H := n7ReductionQuotientRadius (G n) H fg
  rw [rad]
  exact (n7ReductionSchemeIff M (G n) (base n) H fg (ρ ^ m) (pow_pos pos m)).2.2.2.2

#print axioms n7FullSchemeSequence
end
end Q484.PackSeven
