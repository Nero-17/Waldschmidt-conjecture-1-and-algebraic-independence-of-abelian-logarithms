import JPackSevenTwoSided
import JPackSevenWeil
import JPackSevenReductionSource
import JPackSevenCover
open Q484.Main Q484.Geometry Q484.Projection.ProjectiveChart AlgebraicGeometry CategoryTheory
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem n7_finite_chart_translation {p : ℕ} [Fact p.Prime]
    {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {I K : Type} [Fintype I] [Field K] (i : I)
    (R : I → Type) [∀ j, CommRing (R j)] [∀ j, IsNoetherianRing (R j)]
    (π z : ∀ j, R j) (ρ sep : I → ℝ) (hρ : ∀ j, 0 < ρ j) (hs : ∀ j, 0 < sep j)
    (S : Set (Spec (.of L) ⟶ space I K))
    (hmodel : ∀ y ∈ S, inChart y i → ∃ j, ∃ hj : inChart y j,
      (∀ k, ‖affineCoord y j hj k‖ ≤ 1) ∧
      ∃ F : R j →+* valuationSubring p L, ‖(F (π j) : L)‖ = ρ j ∧
        (F (z j) : L) = affineCoord y j hj i ∧
        sep j ≤ n7_reduction_sup F (JPGeoSatIdeal (π j)
          (Ideal.span (Set.range (fun _ : Unit => z j))))) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ S, inChart y i → ∃ j, ∃ hj : inChart y j,
      (∀ k, ‖affineCoord y j hj k‖ ≤ 1) ∧
      2 * c ≤ ‖affineCoord y j hj i‖ ∧
      ∀ b : L, ‖b - affineCoord y j hj i‖ ≤ c → c ≤ ‖b‖ ∧ b ≠ 0 := by
  choose N hN using fun j => n7_distance_two_sided p L (π j) (z j)
  obtain ⟨_,s,_,hs0,_,hall⟩ := common_finite_bounds (show (0 : ℝ) < 1 by norm_num)
    (fun _ : I => (1 : ℝ)) (fun j => ρ j ^ N j * sep j)
    (fun j => mul_pos (pow_pos (hρ j) _) (hs j))
  refine ⟨s / 2,half_pos hs0,?_⟩
  intro y hy hi
  obtain ⟨j,hj,hn,F,hπ,hz,hd⟩ := hmodel y hy hi
  have h := (hN j F).2
  rw [hπ,hz] at h
  have hl := (hall j).2.trans ((mul_le_mul_of_nonneg_left hd (pow_pos (hρ j) (N j)).le).trans h)
  refine ⟨j,hj,hn,by linarith,?_⟩
  intro b hb
  have ht := norm_sub_le b (b - affineCoord y j hj i)
  rw [sub_sub_cancel] at ht
  have hb' : s / 2 ≤ ‖b‖ := by linarith
  exact ⟨hb',norm_pos_iff.mp ((half_pos hs0).trans_le hb')⟩

end Q484.PackSeven
