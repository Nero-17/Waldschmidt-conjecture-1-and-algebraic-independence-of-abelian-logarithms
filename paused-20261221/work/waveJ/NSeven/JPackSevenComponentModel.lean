import JActualSevenCorpet
import JPackSevenWeil

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem corpet_of_weil_components
    (components : ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L],
    Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∀ (K : Type) [Field K] [Algebra K L] (M : IntermediateField ℚ_[p] L)
      [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
      (A : AbelianVariety K) (I : Type) [Fintype I]
      (f : A.variety.left ⟶ space I K) [IsClosedImmersion f],
      f ≫ projection I K = A.variety.hom →
      ∀ (i j : I), ∃ (n : ℕ) (m : Fin n → ℕ) (B : Fin n → ℝ) (err : ℝ)
        (w : Fin n → A.pointsOver L → ℝ),
        ∀ (P : A.pointsOver L), (∃ k : ℕ, 0 < k ∧ k • P = 0) →
        ∀ (hj : inChart (P.toMul.left ≫ f) j),
        (∀ k, ‖affineCoord (P.toMul.left ≫ f) j hj k‖ ≤ 1) →
        inChart (P.toMul.left ≫ f) i →
        0 < ‖affineCoord (P.toMul.left ≫ f) j hj i‖ ∧
        Real.log (1 / ‖affineCoord (P.toMul.left ≫ f) j hj i‖) ≤
          err + ∑ l, (m l : ℝ) * w l P ∧ ∀ l, w l P ≤ B l) :
    corpetReduction := by
  classical
  apply actual_seven_corpet_of_gap
  intro p hp L hL hzero halg hcomp hclosed dense K hK hKL M hfin hKM ht A I hI f hf hproj i j
  obtain ⟨n,m,B,err,w,h⟩ := components p L dense K M A I f hproj i j
  let d := fun P : A.pointsOver L =>
    if hj : inChart (P.toMul.left ≫ f) j then ‖affineCoord (P.toMul.left ≫ f) j hj i‖ else 0
  refine ⟨d,1,0,Real.exp (-(err + ∑ l, (m l : ℝ) * B l)),one_ne_zero,Real.exp_pos _,?_⟩
  intro P tors hj integral
  have hd : d P = ‖affineCoord (P.toMul.left ≫ f) j hj i‖ := by simp [d,hj]
  rw [hd]
  refine ⟨norm_nonneg _, by simp, ?_⟩
  intro hi
  obtain ⟨hpos,hlog,hw⟩ := h P tors hj integral hi
  have hsum : (∑ l, (m l : ℝ) * w l P) ≤ ∑ l, (m l : ℝ) * B l :=
    Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hw l) (Nat.cast_nonneg _)
  rw [one_div, Real.log_inv] at hlog
  refine (Real.exp_le_exp.mpr (show -(err + ∑ l, (m l : ℝ) * B l) ≤
    Real.log ‖affineCoord (P.toMul.left ≫ f) j hj i‖ by linarith)).trans_eq (Real.exp_log hpos)

end Q484.Main
