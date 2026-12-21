import JPackSevenN40
import Q484.Main.Corpet
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem actual40_uniform (source : N7FiniteChartInput)
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (K : Type) [Field K] [Algebra K L] (M : IntermediateField ℚ_[p] L)
    [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
    (A : AbelianVariety K) (I : Type) [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hf : f ≫ projection I K = A.variety.hom) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ (P : A.pointsOver L), (∃ n : ℕ, 0 < n ∧ n • P = 0) →
        ∀ (x : I → L), Normalized (P.toMul.left ≫ f) x →
          ∀ i, x i ≠ 0 → c < ‖x i‖ := by
  choose c hc hd using n7_model_for_n40 source p L dense K M A I f hf
  let S : Finset ℝ := insert 1 (Finset.univ.image c)
  have h1 : (1 : ℝ) ∈ S := Finset.mem_insert_self _ _
  have hS : S.Nonempty := ⟨1,h1⟩
  refine ⟨S.min' hS,?_,Finset.min'_le S 1 h1,?_⟩
  · have hm := Finset.min'_mem S hS
    rcases Finset.mem_insert.mp hm with h | h
    · rw [h]
      exact zero_lt_one
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      exact hi ▸ hc i
  · intro P ht x hx i hi
    have hm : c i ∈ S := Finset.mem_insert.mpr (Or.inr
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    have h := (hd i P ht x hx).resolve_left hi
    rw [reductionDistance_eq] at h
    exact lt_of_le_of_lt (Finset.min'_le S (c i) hm) h
end Q484.Main
