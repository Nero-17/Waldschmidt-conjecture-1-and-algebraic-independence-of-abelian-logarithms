import Q484Recovery026
import JMapSevenN7CrossClosedBall
open Q484.Main CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem n7_torsion_uniform_cross (model : N7ReductionCorpetInput)
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (K : Type) [Field K] [Algebra K L] (M : IntermediateField ℚ_[p] L)
    [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
    (π : n7_integer_ring M) (hirr : Irreducible π)
    (A : AbelianVariety K) (I : Type) [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hf : f ≫ projection I K = A.variety.hom) (i : I) :
    ∃ c : ℝ, 0 < c ∧ (∀ y ∈ {y : Spec (.of L) ⟶ space I K |
      ∃ P : A.pointsOver L, (∃ k : ℕ, 0 < k ∧ k • P = 0) ∧ P.toMul.left ≫ f = y},
      inChart y i → ∃ j, ∃ hj : inChart y j,
      (∀ k, ‖affineCoord y j hj k‖ ≤ 1) ∧ 2 * c ≤ ‖affineCoord y j hj i‖ ∧
      ∀ b : L, ‖b - affineCoord y j hj i‖ ≤ c → c ≤ ‖b‖ ∧ b ≠ 0) ∧
    let c' := min c 1
    0 < c' ∧ c' ≤ 1 ∧
    ∀ {G H : Type} [Fintype G] [Fintype H]
      (P : G → H → MvPolynomial (I ⊕ I ⊕ I) L)
      {V : Type} [PseudoMetricSpace V] (o : V) (a : G → H → V → L),
      (∀ g k, ContinuousAt (a g k) o) →
      ∃ B r : ℝ, 0 < B ∧ 0 < r ∧
        (∀ g k, ∀ m : ↥(n7_common_support P), ‖(P g k).coeff m.val‖ ≤ B) ∧
        (∀ x ∈ Metric.closedBall o r, ∀ g k, ‖a g k x - a g k o‖ < c' / B) ∧
        ∀ T : A.pointsOver L, (∃ n : ℕ, 0 < n ∧ n • T = 0) →
          let y := T.toMul.left ≫ f
          inChart y i → ∀ j (hj : inChart y j),
          let X := affineCoord y j hj
          (∀ k, ‖X k‖ ≤ 1) →
          2*c ≤ ‖X i‖ ∧
          ∀ x ∈ Metric.closedBall o r, ∀ (g : G) (Y Z : I → L) (jZ : I),
            (∀ k, ‖Y k‖ ≤ 1) → (∀ k, ‖Z k‖ ≤ 1) → ‖Z jZ‖ = 1 →
            X i * Z jZ - X jZ * Z i =
              ∑ k, MvPolynomial.eval (Sum.elim X (Sum.elim Y Z)) (P g k) *
                (a g k x - a g k o) →
            ‖X i * Z jZ - X jZ * Z i‖ < c' ∧ c' ≤ ‖Z i‖ ∧ Z i ≠ 0 := by
  obtain ⟨c,hc,lower⟩ := n7_recovery026_torsion_lower model p L dense K M π hirr A I f hf i
  refine ⟨c,hc,lower,?_⟩
  intro c'
  have pos : 0 < c' := lt_min hc zero_lt_one
  refine ⟨pos,min_le_right _ _,?_⟩
  intro G H _ _ P V _ o a ha
  obtain ⟨B,r,hB,hr,coeff,small,cross⟩ := n7_cross_closed_ball p P pos o a ha
  refine ⟨B,r,hB,hr,coeff,small,?_⟩
  intro T hT y hi j hj X hX
  obtain ⟨j₀,h₀,bounded,sep,_⟩ := lower y ⟨T,hT,rfl⟩ hi
  rw [affineCoord_mul y j₀ j h₀ hj i, norm_mul] at sep
  have lowerX : 2*c ≤ ‖X i‖ :=
    sep.trans (mul_le_of_le_one_left (norm_nonneg _) (bounded j))
  refine ⟨lowerX,?_⟩
  intro x hx g Y Z jZ hY hZ unit expansion
  exact cross x hx g X Y Z i jZ hX hY hZ expansion unit
    ((min_le_left c 1).trans ((by linarith only [hc] : c ≤ 2*c).trans lowerX))

#print axioms n7_torsion_uniform_cross
end Q484.PackSeven
