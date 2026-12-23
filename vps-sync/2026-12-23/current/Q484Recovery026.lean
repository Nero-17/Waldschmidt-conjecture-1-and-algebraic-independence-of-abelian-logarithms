import Q484Recovery022
import Q484Recovery024
import Q484Recovery033
import Q484Recovery028
import JPackSevenOffSequence
import JPackSevenTorsionCover
import JPackSevenChartPoint
import JPackSevenNoSequence
import JPackSevenOffNoSequence
open Q484.Main CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem n7_recovery026_torsion_lower (model : N7ReductionCorpetInput)
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (K : Type) [Field K] [Algebra K L] (M : IntermediateField ℚ_[p] L)
    [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
    (π : n7_integer_ring M) (hirr : Irreducible π)
    (A : AbelianVariety K) (I : Type) [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hf : f ≫ projection I K = A.variety.hom) (i : I) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ {y : Spec (.of L) ⟶ space I K |
      ∃ P : A.pointsOver L, (∃ k : ℕ, 0 < k ∧ k • P = 0) ∧ P.toMul.left ≫ f = y},
      inChart y i → ∃ j, ∃ hj : inChart y j,
      (∀ k, ‖affineCoord y j hj k‖ ≤ 1) ∧ 2 * c ≤ ‖affineCoord y j hj i‖ ∧
      ∀ b : L, ‖b - affineCoord y j hj i‖ ≤ c → c ≤ ‖b‖ ∧ b ≠ 0 := by
  classical
  letI : IsDiscreteValuationRing (n7_integer_ring M) := n7_integer_dvr M
  let O := n7_integer_ring M
  let S : Set (Spec (.of L) ⟶ space I K) :=
    {y | ∃ P : A.pointsOver L, (∃ k : ℕ, 0 < k ∧ k • P = 0) ∧ P.toMul.left ≫ f = y}
  let X := fun j : I => N7OffChartPoint A L f i j
  let U := fun j : I => {v : I → valuationSubring p L |
    ∃ (Q : A.pointsOver L) (h : inChart (Q.toMul.left ≫ f) j),
      ∀ k, (v k : L) = affineCoord (Q.toMul.left ≫ f) j h k}
  let D := fun j : I => integralChartIdeal (U j)
  let c := fun j : I => ((Ideal.Quotient.mk (D j)).comp MvPolynomial.C).comp (n7_integer_map M)
  let x := fun (j t : I) => Ideal.Quotient.mk (D j) (MvPolynomial.X t)
  let R := fun j : I => N7ChartRing (c j) (x j)
  letI : ∀ j, IsNoetherianRing (R j) := fun j => n7_chart_noetherian (c j) (x j)
  let πR : ∀ j, R j := fun j => algebraMap O (R j) π
  let z : ∀ j, R j := fun j =>
    Ideal.Quotient.mk (RingHom.ker (n7_chart_map (c j) (x j))) (MvPolynomial.X i)
  let a := fun (j : I) (P : X j) => n7_off_coordinates (p := p) f i j P
  have ha (j : I) (P : X j) : a j P ∈ U j :=
    ⟨P.val,P.property.2.2.choose,fun _ => rfl⟩
  have he (j : I) (P : X j) : ∀ u ∈ D j, MvPolynomial.aeval (a j P) u = 0 :=
    integralChartIdeal_eval (ha j P)
  let F : ∀ j, X j → R j →+* valuationSubring p L :=
    fun j P => (chartEval (a j P) (D j) (he j P)).comp (n7_chart_inclusion (c j) (x j))
  let ρ := fun _ : I => ‖(n7_integer_map M π : L)‖
  have hρ : ∀ j, 0 < ρ j := fun _ => norm_pos_iff.mpr (n7_integer_small M π hirr).1
  have hπ (j : I) (P : X j) : ‖(F j P (πR j) : L)‖ = ρ j := by
    have hcoeff : F j P (πR j) = n7_integer_map M π :=
      (n7_chart_point_coefficient_coordinate M π hirr (U j) (a j P) (ha j P) i).1
    exact congrArg (fun v : valuationSubring p L => ‖(v : L)‖) hcoeff
  refine n7_finite_chart_of_no_sequence (p := p) (L := L) i R πR z ρ hρ S X F hπ ?_ ?_
  · rintro y ⟨T,hT,rfl⟩ hi
    obtain ⟨j,φ,_,Q,hQ,_⟩ := n7_recovery028_torsion_chart_sequence (p := p)
      f i (fun _ => T) (fun _ => hT) (fun _ => hi)
    have same : (Q 0).val = T := hQ 0
    subst T
    let P : X j := Q 0
    have hcoord : F j P (z j) = a j P i :=
      (n7_chart_point_coefficient_coordinate M π hirr (U j) (a j P) (ha j P) i).2.1
    refine ⟨j,P.property.2.2.choose,P.property.2.2.choose_spec,P,?_⟩
    exact congrArg (fun v : valuationSubring p L => (v : L)) hcoord
  · intro j P hlim
    exact n7_recovery033_off_no_sequence model p L dense K M π hirr A I f hf i j P hlim

end Q484.PackSeven

