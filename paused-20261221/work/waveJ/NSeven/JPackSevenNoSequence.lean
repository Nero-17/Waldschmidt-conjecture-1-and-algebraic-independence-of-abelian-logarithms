import JPackSevenFiniteChartTranslation
open Q484.Main Q484.Geometry Q484.Projection.ProjectiveChart AlgebraicGeometry CategoryTheory Filter Topology
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem n7_positive_of_no_sequence {X : Type*} (d : X → ℝ) (hn : ∀ x, 0 ≤ d x)
    (h : ∀ a : ℕ → X, Tendsto (d ∘ a) atTop (𝓝 0) → False) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ d x := by
  by_contra! hf
  choose a ha using fun n : ℕ => hf (1 / ((n : ℝ) + 1)) (by positivity)
  apply h a
  exact squeeze_zero (fun n => hn (a n)) (fun n => (ha n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem n7_finite_chart_of_no_sequence {p : ℕ} [Fact p.Prime]
    {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {I K : Type} [Fintype I] [Field K] (i : I)
    (R : I → Type) [∀ j, CommRing (R j)] [∀ j, IsNoetherianRing (R j)]
    (π z : ∀ j, R j) (ρ : I → ℝ) (hρ : ∀ j, 0 < ρ j)
    (S : Set (Spec (.of L) ⟶ space I K))
    (X : I → Type) (F : ∀ j, X j → R j →+* valuationSubring p L)
    (hπ : ∀ j a, ‖(F j a (π j) : L)‖ = ρ j)
    (hcover : ∀ y ∈ S, inChart y i → ∃ j, ∃ hj : inChart y j,
      (∀ k, ‖affineCoord y j hj k‖ ≤ 1) ∧
      ∃ a : X j, (F j a (z j) : L) = affineCoord y j hj i)
    (hseq : ∀ j, ∀ a : ℕ → X j, Tendsto (fun n => n7_reduction_sup (F j (a n))
      (JPGeoSatIdeal (π j) (Ideal.span (Set.range (fun _ : Unit => z j))))) atTop (𝓝 0) → False) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ S, inChart y i → ∃ j, ∃ hj : inChart y j,
      (∀ k, ‖affineCoord y j hj k‖ ≤ 1) ∧
      2 * c ≤ ‖affineCoord y j hj i‖ ∧
      ∀ b : L, ‖b - affineCoord y j hj i‖ ≤ c → c ≤ ‖b‖ ∧ b ≠ 0 := by
  let d := fun j (a : X j) => n7_reduction_sup (F j a)
    (JPGeoSatIdeal (π j) (Ideal.span (Set.range (fun _ : Unit => z j))))
  have hn (j : I) (a : X j) : 0 ≤ d j a := by
    obtain ⟨_,h⟩ := n7_distance_two_sided p L (π j) (z j)
    exact (norm_nonneg _).trans (h (F j a)).1
  choose sep hs hsep using fun j => n7_positive_of_no_sequence (d j) (hn j) (hseq j)
  apply n7_finite_chart_translation (p := p) (L := L) i R π z ρ sep hρ hs S
  intro y hy hi
  obtain ⟨j,hj,hm,a,ha⟩ := hcover y hy hi
  exact ⟨j,hj,hm,F j a,hπ j a,ha,hsep j a⟩

end Q484.PackSeven

