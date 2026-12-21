import JPackSevenReductionSource
open Q484.Main CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {K I : Type} [Field K] [Algebra K L] [Fintype I]
    {A : AbelianVariety K} (f : A.variety.left ⟶ space I K) (i j : I)

abbrev N7OffChartPoint (A : AbelianVariety K) (L : Type) [NontriviallyNormedField L]
    [Algebra K L] (f : A.variety.left ⟶ space I K) (i j : I) :=
  {P : A.pointsOver L // (∃ k : ℕ, 0 < k ∧ k • P = 0) ∧ inChart (P.toMul.left ≫ f) i ∧
    ∃ hj : inChart (P.toMul.left ≫ f) j, ∀ k, ‖affineCoord (P.toMul.left ≫ f) j hj k‖ ≤ 1}

def n7_off_coordinates
    (P : N7OffChartPoint A L f i j) (k : I) : valuationSubring p L :=
  ⟨affineCoord (P.val.toMul.left ≫ f) j P.property.2.2.choose k,P.property.2.2.choose_spec k⟩

theorem n7_off_sequence (P : ℕ → N7OffChartPoint A L f i j) :
    let S := {v : I → valuationSubring p L | ∃ (Q : A.pointsOver L)
      (h : inChart (Q.toMul.left ≫ f) j),
      ∀ k, (v k : L) = affineCoord (Q.toMul.left ≫ f) j h k}
    let a := fun n => n7_off_coordinates (p := p) f i j (P n)
    (∀ n, ∃ k : ℕ, 0 < k ∧ k • (P n).val = 0) ∧
    (∀ n, inChart ((P n).val.toMul.left ≫ f) i) ∧
    ∃ hj : ∀ n, inChart ((P n).val.toMul.left ≫ f) j,
      (∀ n k, (a n k : L) = affineCoord ((P n).val.toMul.left ≫ f) j (hj n) k) ∧
      ∀ n, ∀ x ∈ integralChartIdeal S, MvPolynomial.aeval (a n) x = 0 := by
  intro S a
  refine ⟨fun n => (P n).property.1,fun n => (P n).property.2.1,
    fun n => (P n).property.2.2.choose,fun _ _ => rfl,?_⟩
  intro n
  have hm : a n ∈ S := ⟨(P n).val,(P n).property.2.2.choose,fun _ => rfl⟩
  exact integralChartIdeal_eval hm

end
end Q484.PackSeven

