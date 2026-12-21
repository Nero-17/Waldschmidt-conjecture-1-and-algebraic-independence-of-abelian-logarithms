import JPackSevenActualChart
import JPackSevenChartFlat
import JPackSevenUniformizer
open Q484.PackSeven

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
def N7DVRCorpetInput : Prop :=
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

theorem n7_actual_of_dvr
    (dvr : ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
      [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
      (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M],
      IsDiscreteValuationRing (n7_integer_ring M))
    (model : N7DVRCorpetInput) : N7ChartCorpetInput := by
  intro p hp L hL hzero halg hcomp hclosed dense K hK hKL M hfin hKM ht
  letI : IsDiscreteValuationRing (n7_integer_ring M) := dvr p L M
  obtain ⟨π,hπ,hfac⟩ := n7_uniformizer (n7_integer_ring M)
  obtain ⟨hne,hsmall⟩ := n7_integer_small M π hπ
  refine ⟨n7_integer_ring M,inferInstance,n7_integer_mem M,n7_integer_map M,π,
    fun _ => rfl,hne,hsmall,hfac,?_⟩
  intro A I hI f hf hproj i j S D c x R z J
  have hinj : Function.Injective (n7_integer_map M) := by
    intro a b hab
    exact Subtype.ext (Subtype.ext (congrArg (fun t : valuationSubring p L => (t : L)) hab))
  exact model p L dense K M π hπ A I f hproj i j (n7_chart_flat (n7_integer_map M) hinj S)

end Q484.Main
