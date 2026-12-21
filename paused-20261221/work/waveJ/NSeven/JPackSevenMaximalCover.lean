import JPackSevenChartUnit
open Q484.Main CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
namespace Q484.PackSeven

theorem n7_exists_normalized_chart
    {K L I : Type} [Field K] [NontriviallyNormedField L] [Fintype I]
    (y : Spec (.of L) ⟶ space I K) (i : I) (hi : inChart y i) :
    ∃ j, ∃ hj : inChart y j,
      (∀ k, ‖affineCoord y j hj k‖ ≤ 1) ∧ affineCoord y j hj i ≠ 0 := by
  classical
  have hne : (Finset.univ : Finset I).Nonempty := ⟨i,Finset.mem_univ i⟩
  obtain ⟨j,_,hjmax⟩ := Finset.exists_mem_eq_sup' hne (fun k => ‖affineCoord y i hi k‖)
  have hmax (k : I) : ‖affineCoord y i hi k‖ ≤ ‖affineCoord y i hi j‖ := by
    exact (Finset.le_sup' (fun a => ‖affineCoord y i hi a‖) (Finset.mem_univ k)).trans_eq hjmax
  have hjpos : 0 < ‖affineCoord y i hi j‖ := by
    have hi1 := hmax i
    rw [affineCoord_self y i hi,norm_one] at hi1
    exact zero_lt_one.trans_le hi1
  have hj : inChart y j := (affineCoord_ne y i hi j).mp (norm_pos_iff.mp hjpos)
  refine ⟨j,hj,?_,(affineCoord_ne y j hj i).mpr hi⟩
  intro k
  have hk := hmax k
  rw [affineCoord_mul y i j hi hj k,norm_mul] at hk
  exact le_of_mul_le_mul_left (hk.trans_eq (mul_one _).symm) hjpos

end Q484.PackSeven

