import JPackSevenFiniteExtension
import JPackSevenReductionSup
import JPackSevenGenericFiber
open Q484.PackSeven

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
def N7ReductionCorpetInput : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L],
    Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∀ (K : Type) [Field K] [Algebra K L] (M : IntermediateField ℚ_[p] L)
      [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
      , let O := n7_integer_ring M
      let coeffMap := n7_integer_map M
      ∀ (π : O), Irreducible π →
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
      Module.Flat O R →
      Module.Flat O (R ⧸ J) →
      Ideal.map (algebraMap R (Localization.Away (algebraMap O R π))) J =
        Ideal.map (algebraMap R (Localization.Away (algebraMap O R π)))
          (Ideal.span (Set.range (fun _ : Unit => z))) →
        ∀ (P : ℕ → A.pointsOver L),
        (∀ n, ∃ m : ℕ, 0 < m ∧ m • P n = 0) →
        ∀ (hj : ∀ n, inChart ((P n).toMul.left ≫ f) j),
        ∀ a : ℕ → I → valuationSubring p L,
        (∀ n k, (a n k : L) = affineCoord ((P n).toMul.left ≫ f) j (hj n) k) →
        ∀ hD : ∀ n, ∀ x ∈ D, MvPolynomial.aeval (a n) x = 0,
        Tendsto (fun n => n7_reduction_sup
          ((chartEval (a n) D (hD n)).comp (n7_chart_inclusion c x)) J) atTop (𝓝 0) →
          ∀ᶠ n in atTop, ¬ inChart ((P n).toMul.left ≫ f) i

theorem n7_dvr_of_reduction (model : N7ReductionCorpetInput) : N7DVRCorpetInput := by
  intro p hp L hL hzero halg hcomp hclosed dense K hK hKL M hfin hKM ht O coeffMap π hirr
  intro A I hI f hf hproj i j S D c x R z J hflat hclosedflat k q hq g P tors hj a ha he hlim
  exact model p L dense K M π hirr A I f hproj i j hflat hclosedflat
    (n7_generic_fiber (algebraMap O R π) (Ideal.span (Set.range (fun _ : Unit => z))))
    P tors hj a ha he
    (n7_reduction_of_chart D (n7_chart_inclusion c x) a he J q hq hlim)

theorem n7_reduction_for_n40 (model : N7ReductionCorpetInput) : corpetModel :=
  n7_finite_extension_for_n40 (n7_dvr_of_reduction model)

end Q484.Main
