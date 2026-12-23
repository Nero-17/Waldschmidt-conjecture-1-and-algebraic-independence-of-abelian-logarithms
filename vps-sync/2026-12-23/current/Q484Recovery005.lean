import JPackSevenCover
import JPackSevenTorsionLower
open Q484.Main CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem n7_recovery005_uniform_on_finite_charts {I : Type} [Fintype I]
    (X : I → Type) (d : ∀ j, X j → ℝ)
    (hn : ∀ j x, 0 ≤ d j x)
    (hseq : ∀ j, ∀ x : ℕ → X j, Tendsto (d j ∘ x) atTop (𝓝 0) → False) :
    ∃ c : ℝ, 0 < c ∧ ∀ j, ∀ x : X j, c ≤ d j x := by
  classical
  let D : (Σ j, X j) → ℝ := fun x => d x.1 x.2
  suffices ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ D x by
    obtain ⟨c,hc,h⟩ := this
    exact ⟨c,hc,fun j x => h ⟨j,x⟩⟩
  apply n7_positive_of_no_sequence D (fun x => hn x.1 x.2)
  intro a ha
  obtain ⟨j,φ,hφ,hj⟩ := n7_chart_subsequence
    (fun j n => ∃ x : X j, a n = ⟨j,x⟩) (fun n => ⟨(a n).1,(a n).2,rfl⟩)
  choose x hx using hj
  apply hseq j x
  apply (ha.comp hφ.tendsto_atTop).congr'
  apply Eventually.of_forall
  intro n
  change D (a (φ n)) = d j (x n)
  exact congrArg D (hx n)

theorem n7_recovery005_torsion_separation (model : N7ReductionCorpetInput)
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (K : Type) [Field K] [Algebra K L] (M : IntermediateField ℚ_[p] L)
    [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
    (π : n7_integer_ring M) (hirr : Irreducible π)
    (A : AbelianVariety K) (I : Type) [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hf : f ≫ projection I K = A.variety.hom) (i : I) :
    ∃ c : ℝ, 0 < c ∧ ∀ j, ∀ P : N7OffChartPoint A L f i j,
      c ≤ n7_dm_dist M π
        {v : I → valuationSubring p L | ∃ (Q : A.pointsOver L)
          (h : inChart (Q.toMul.left ≫ f) j),
          ∀ k, (v k : L) = affineCoord (Q.toMul.left ≫ f) j h k}
        i (n7_off_coordinates (p := p) f i j P)
        ⟨P.val,P.property.2.2.choose,fun _ => rfl⟩ := by
  let X := fun j : I => N7OffChartPoint A L f i j
  let U := fun j : I => {v : I → valuationSubring p L |
    ∃ (Q : A.pointsOver L) (h : inChart (Q.toMul.left ≫ f) j),
      ∀ k, (v k : L) = affineCoord (Q.toMul.left ≫ f) j h k}
  let d := fun j (P : X j) => n7_dm_dist M π (U j) i
    (n7_off_coordinates (p := p) f i j P) ⟨P.val,P.property.2.2.choose,fun _ => rfl⟩
  apply n7_recovery005_uniform_on_finite_charts X d
  · intro j P
    letI : IsDiscreteValuationRing (n7_integer_ring M) := n7_integer_dvr M
    let D := integralChartIdeal (U j)
    let c := ((Ideal.Quotient.mk D).comp MvPolynomial.C).comp (n7_integer_map M)
    let x := fun t : I => Ideal.Quotient.mk D (MvPolynomial.X t)
    let R := N7ChartRing c x
    letI : IsNoetherianRing R := n7_chart_noetherian c x
    let z : R := Ideal.Quotient.mk (RingHom.ker (n7_chart_map c x)) (MvPolynomial.X i)
    let a := n7_off_coordinates (p := p) f i j P
    have ha : a ∈ U j := ⟨P.val,P.property.2.2.choose,fun _ => rfl⟩
    let F := (chartEval a D (integralChartIdeal_eval ha)).comp (n7_chart_inclusion c x)
    obtain ⟨_,h⟩ := n7_distance_two_sided p L (algebraMap (n7_integer_ring M) R π) z
    exact (norm_nonneg _).trans (h F).1
  · intro j P h
    exact n7_off_no_sequence model p L dense K M π hirr A I f hf i j P h

end Q484.PackSeven
