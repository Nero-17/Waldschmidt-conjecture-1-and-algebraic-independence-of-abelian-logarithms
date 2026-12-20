import Q484.JointCrystal.Entry75JinCoordinateCut
import Q484.HeightFull.ChosenIdealWord
import Q484.HeightComplex.GridNodeMass
namespace Q484.HeightGrid
open Q484.Signed.Direct Q484.Smooth Q484.HeightDisk Q484.Tensor MvPolynomial NumberField
open scoped Classical NumberField
variable {K V : Type} [NormedField K] [NumberField K]
noncomputable def guardCoordinateScalar (p d : ℕ) (x : ℕ → K) (s : K) (j : ℕ) :=
  ((p:K)^3)^d * (x j / (j.factorial:K)) * s^j

theorem guardCoordinatePrice (p d : ℕ) (x : ℕ → K) (s : K) (i : V) (cut : ℕ)
    (E : Ideal (𝓞 K)) (τ : K →ₐ[ℚ] ℂ) (B : ℝ)
    (hc : ∀ j ≤ cut, IdealClears E (guardCoordinateScalar p d x s j))
    (ha : ∀ j ≤ cut, ‖τ (guardCoordinateScalar p d x s j)‖ ≤ B) :
    let P := jetCut (jinCoordinateLayer p d x s i) cut
    gridIdealClear E P ∧ P.totalDegree ≤ cut ∧ nodeMass τ 1 P ≤ ((cut:ℝ)+1)*B := by
  intro P
  have eq (j : ℕ) : jinCoordinateLayer p d x s i j =
      C (guardCoordinateScalar p d x s j) * X i ^ j := by
    simp only [jinCoordinateLayer,guardCoordinateScalar,mul_pow,map_mul,map_pow,mul_assoc]
  refine ⟨?_,?_,?_⟩
  · have hx : gridIdealClear (⊤ : Ideal (𝓞 K)) (X i) := by
      intro m
      rw [coeff_X]
      split
      · exact fun a _ => ⟨a,by simp⟩
      · exact fun _ _ => ⟨0,by simp⟩
    refine gridIdealClear.sum _ _ _ ?_
    intro j hj
    rw [eq]
    simpa only [← Ideal.one_eq_top,one_pow,mul_one] using (gridIdealClear.of_scalar (V:=V) (hc j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))).mul (hx.pow j)
  · refine jetCut_degree _ _ 0 ?_
    intro j _
    rw [eq]
    refine (totalDegree_mul _ _).trans ?_
    simp only [totalDegree_C,zero_add,add_zero]
    simpa using totalDegree_pow (X i : MvPolynomial V K) j
  · unfold P jetCut
    rw [gridNodeSimplex,map_sum]
    refine (simplexMass_sum _ _).trans ?_
    have hb : (∑ _j ∈ Finset.range (cut+1), B) = ((cut:ℝ)+1)*B := by simp
    rw [← hb]
    refine Finset.sum_le_sum ?_
    intro j hj
    rw [eq,map_mul,MvPolynomial.map_C,map_pow,MvPolynomial.map_X]
    refine (simplexMass_mul _ _).trans ?_
    have hx : simplexMass (X i ^ j : MvPolynomial V ℂ) ≤ 1 :=
      (simplexMass_pow _ _).trans (pow_le_one₀ (simplexMass_nonneg _) (simplexMass_X _))
    exact (mul_le_of_le_one_right (simplexMass_nonneg _) hx).trans
      ((simplexMass_C _).trans (ha _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
#print axioms guardCoordinatePrice
end Q484.HeightGrid


