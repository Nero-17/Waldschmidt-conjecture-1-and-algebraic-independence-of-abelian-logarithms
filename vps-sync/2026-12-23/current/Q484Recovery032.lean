import Q484Recovery023
import Q484Recovery027
import JPackSevenScanlonCall
open Q484.PackSeven CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
theorem n7_recovery032_corpet
    (components : ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L],
    Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∀ (K : Type) [Field K] [Algebra K L] (M : IntermediateField ℚ_[p] L)
      [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
      (A : AbelianVariety K) (I : Type) [Fintype I]
      (f : A.variety.left ⟶ space I K) [IsClosedImmersion f],
      f ≫ projection I K = A.variety.hom →
      ∀ (i j : I), ∃ (n : ℕ) (m : Fin n → ℕ) (D : Fin n → Set (A.pointsOver L))
        (err : ℝ) (w : Fin n → A.pointsOver L → ℝ),
        {P : A.pointsOver L | ¬ inChart (P.toMul.left ≫ f) i} = (⋃ l, D l) ∧
        (∀ l, ∃ B : ℝ, ∀ P : A.pointsOver L,
          (∃ k : ℕ, 0 < k ∧ k • P = 0) → P ∉ D l → w l P ≤ B) ∧
        ∀ P : A.pointsOver L, ∀ hj : inChart (P.toMul.left ≫ f) j,
        (∀ k, ‖affineCoord (P.toMul.left ≫ f) j hj k‖ ≤ 1) →
        inChart (P.toMul.left ≫ f) i →
        |Real.log (Finset.univ.sup' (show (Finset.univ : Finset I).Nonempty from
          ⟨j,Finset.mem_univ j⟩) (fun k => ‖affineCoord (P.toMul.left ≫ f) j hj k‖) /
          ‖affineCoord (P.toMul.left ≫ f) j hj i‖) - ∑ l, (m l : ℝ) * w l P| ≤ err) :
    corpetReduction := by
  apply corpet_of_weil_components
  intro p hp L hL hzero halg hcomp hclosed dense K hK hKL M hfin hKM ht A I hI f hf hproj i j
  obtain ⟨n,m,D,err,w,hD,scan,hadd⟩ := components p L dense K M A I f hproj i j
  obtain ⟨_,B,hB⟩ := n7_recovery023_support _ D hD w scan
  refine ⟨n,m,B,err,w,?_⟩
  intro P tors hj hint hi
  obtain ⟨_,hpos,he⟩ := n7_weil_maximal_chart (P.toMul.left ≫ f) i j hj hint hi
  have avoid := (hB P tors (fun h => h hi)).1
  refine ⟨hpos,he.symm.trans_le ?_,fun l => (avoid l).2⟩
  exact sub_le_iff_le_add.mp (abs_le.mp (hadd P hj hint hi)).2

end Q484.Main
