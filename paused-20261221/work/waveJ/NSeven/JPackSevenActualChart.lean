import JPackSevenChartInstance
import JPackSevenRingSource
open Q484.PackSeven

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
def N7ChartCorpetInput : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L],
    Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∀ (K : Type) [Field K] [Algebra K L] (M : IntermediateField ℚ_[p] L)
      [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
      , ∃ (O : Subring M), IsDedekindDomain O ∧
      (∀ b : M, b ∈ O ↔ ‖(b : L)‖ ≤ 1) ∧
      ∃ (coeffMap : O →+* valuationSubring p L) (π : O),
      (∀ b : O, (coeffMap b : L) = ((b : M) : L)) ∧
      (coeffMap π : L) ≠ 0 ∧ ‖(coeffMap π : L)‖ < 1 ∧
      (∀ b : O, b ≠ 0 → ∃ u : Oˣ, ∃ n : ℕ, b = (u : O) * π ^ n) ∧
      ∀
      (A : AbelianVariety K) (I : Type) [Fintype I]
      (f : A.variety.left ⟶ space I K) [IsClosedImmersion f],
      f ≫ projection I K = A.variety.hom →
      ∀ (i j : I),
      let S := {v : I → valuationSubring p L | ∃ (Q : A.pointsOver L)
        (h : inChart (Q.toMul.left ≫ f) j),
        ∀ k, (v k : L) = affineCoord (Q.toMul.left ≫ f) j h k}
      let D := integralChartIdeal S
      let c := ((Ideal.Quotient.mk D).comp MvPolynomial.C).comp coeffMap
      let x := fun t : I => Ideal.Quotient.mk D (MvPolynomial.X t)
      let R := N7ChartRing c x
      let z := Ideal.Quotient.mk (RingHom.ker (n7_chart_map c x)) (MvPolynomial.X i)
      let J := JPGeoSatIdeal (algebraMap O R π) (Ideal.span (Set.range (fun _ : Unit => z)))
      Module.Flat O (R ⧸ J) → ∀ k : ℕ, ∀ q : Fin (k+1) → R,
        Ideal.span (Set.range q) = J →
        let g := fun l => n7_chart_inclusion c x (q l)
        ∀ (P : ℕ → A.pointsOver L),
        (∀ n, ∃ m : ℕ, 0 < m ∧ m • P n = 0) →
        ∀ (hj : ∀ n, inChart ((P n).toMul.left ≫ f) j),
        ∀ a : ℕ → I → valuationSubring p L,
        (∀ n k, (a n k : L) = affineCoord ((P n).toMul.left ≫ f) j (hj n) k) →
        ∀ hD : ∀ n, ∀ x ∈ D, MvPolynomial.aeval (a n) x = 0,
        Tendsto (fun n => Finset.univ.sup' Finset.univ_nonempty
          (fun l => ‖(chartEval (a n) D (hD n) (g l) : L)‖)) atTop (𝓝 0) →
          ∀ᶠ n in atTop, ¬ inChart ((P n).toMul.left ≫ f) i

theorem n7_ring_of_actual_chart (model : N7ChartCorpetInput) : N7RingInput := by
  intro p hp L hL hzero halg hcomp hclosed dense K hK hKL M hfin hKM ht A I hI f hf hproj i j
  obtain ⟨O,hO,hball,coeffMap,π,hcoeffMap,hne,hsmall,hfac,hcor⟩ := model p L dense K M
  letI : IsDedekindDomain O := hO
  let S := {v : I → valuationSubring p L | ∃ (Q : A.pointsOver L)
    (h : inChart (Q.toMul.left ≫ f) j),
    ∀ k, (v k : L) = affineCoord (Q.toMul.left ≫ f) j h k}
  let D := integralChartIdeal S
  refine ⟨coeffMap π,hne,hsmall,?_⟩
  apply n7_ring_of_chart M O hball coeffMap hcoeffMap π hfac ((Ideal.Quotient.mk D).comp MvPolynomial.C)
    (fun t : I => Ideal.Quotient.mk D (MvPolynomial.X t)) i
  exact hcor A I f hproj i j

theorem n7_chart_for_n40 (model : N7ChartCorpetInput) : corpetModel :=
  n7_ring_for_n40 (n7_ring_of_actual_chart model)

end Q484.Main
