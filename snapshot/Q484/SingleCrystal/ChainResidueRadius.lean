import Mathlib

namespace Q484.Height.FW
open Metric Filter Topology
open scoped Classical

theorem chainResidueRadius (V : Finset ℂ) (D : Set ℂ) (hD : IsOpen D)
    (inside : ∀ x ∈ V, x ∈ D) :
    ∃ R : ℝ, 0 < R ∧ (∀ x ∈ V, ball x (2*R) ⊆ D) ∧
      ∀ x ∈ V, ∀ y ∈ V, x ≠ y → 4*R ≤ ‖x-y‖ := by
  have localBall (x : ℂ) (hx : x ∈ V) :
      ∃ r : ℝ, 0 < r ∧ ball x (4*r) ⊆ D ∧
        ∀ y ∈ V, x ≠ y → 4*r ≤ ‖x-y‖ := by
    have ho := hD.sdiff ((V.erase x).finite_toSet.isClosed)
    have mem : x ∈ D \ (↑(V.erase x) : Set ℂ) := ⟨inside x hx,by simp⟩
    obtain ⟨δ,pos,sub⟩ := Metric.isOpen_iff.mp ho x mem
    refine ⟨δ/4,by positivity,?_,?_⟩
    · rw [show 4*(δ/4) = δ by ring]
      exact fun _ h => (sub h).1
    · intro y hy ne
      rw [show 4*(δ/4) = δ by ring,← dist_eq_norm,dist_comm]
      exact le_of_not_gt fun h => (sub (Metric.mem_ball.mpr h)).2
        (Finset.mem_erase.mpr ⟨Ne.symm ne,hy⟩)
  choose! r hr using localBall
  obtain ⟨R,hR,bound⟩ : ∃ R : ℝ, 0 < R ∧ ∀ x ∈ V, R ≤ r x := by
    by_cases hn : V.Nonempty
    · obtain ⟨x,hx,hmin⟩ := V.exists_min_image r hn
      exact ⟨r x,(hr x hx).1,hmin⟩
    · exact ⟨1,one_pos,fun x hx => (hn ⟨x,hx⟩).elim⟩
  refine ⟨R,hR,?_,?_⟩
  · intro x hx
    exact (ball_subset_ball (by linarith [bound x hx] : 2*R ≤ 4*r x)).trans (hr x hx).2.1
  · intro x hx y hy hne
    exact le_trans (by linarith [bound x hx]) ((hr x hx).2.2 y hy hne)

#print axioms chainResidueRadius
end Q484.Height.FW
