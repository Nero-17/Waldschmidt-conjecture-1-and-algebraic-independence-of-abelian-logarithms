import Q484Recovery030
import JPackSevenCover
import JPackSevenOffSequence
open Q484.Main CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem n7_recovery028_torsion_chart_sequence
    {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {K I : Type} [Field K] [Algebra K L] [Fintype I]
    {A : AbelianVariety K} (f : A.variety.left ⟶ space I K) (i : I)
    (P : ℕ → A.pointsOver L) (ht : ∀ n, ∃ k : ℕ, 0 < k ∧ k • P n = 0)
    (hi : ∀ n, inChart ((P n).toMul.left ≫ f) i) :
    ∃ j : I, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ Q : ℕ → N7OffChartPoint A L f i j, (∀ n, (Q n).val = P (φ n)) ∧
    let S := {v : I → valuationSubring p L | ∃ (T : A.pointsOver L)
      (h : inChart (T.toMul.left ≫ f) j),
      ∀ k, (v k : L) = affineCoord (T.toMul.left ≫ f) j h k}
    let a := fun n => n7_off_coordinates (p := p) f i j (Q n)
    (∀ n, ∃ k : ℕ, 0 < k ∧ k • (Q n).val = 0) ∧
    (∀ n, inChart ((Q n).val.toMul.left ≫ f) i) ∧
    ∃ hj : ∀ n, inChart ((Q n).val.toMul.left ≫ f) j,
      (∀ n k, (a n k : L) = affineCoord ((Q n).val.toMul.left ≫ f) j (hj n) k) ∧
      (∀ n, (a n i : L) ≠ 0) ∧
      ∀ n, ∀ x ∈ integralChartIdeal S, MvPolynomial.aeval (a n) x = 0 := by
  classical
  have cover (n : ℕ) : ∃ j, ∃ Q : N7OffChartPoint A L f i j, Q.val = P n := by
    obtain ⟨j,hj,_,_,_,hmax,_,_⟩ :=
      n7_recovery030_integral_chart_change (p := p) ((P n).toMul.left ≫ f) i (hi n)
    exact ⟨j,⟨P n,ht n,hi n,hj,hmax⟩,rfl⟩
  obtain ⟨j,φ,hφ,h⟩ := n7_chart_subsequence
    (fun j n => ∃ Q : N7OffChartPoint A L f i j, Q.val = P n) cover
  choose Q hQ using h
  obtain ⟨htQ,hiQ,hj,ha,he⟩ := n7_off_sequence (p := p) f i j Q
  refine ⟨j,φ,hφ,Q,hQ,htQ,hiQ,hj,ha,?_,he⟩
  intro n
  exact (affineCoord_ne _ j (Q n).property.2.2.choose i).mpr (hiQ n)

end Q484.PackSeven
