import JTTreeKernel
import Mathlib.Data.Real.Basic

namespace Q484.Curve

variable {V Z ι : Type*} [AddCommGroup V] [Module ℝ V]
  [Nontrivial V] [AddCommGroup Z]

theorem ker_nontrivial_of_span_eq_top (q : V →+ Z)
    (h : Submodule.span ℝ (q.ker : Set V) = ⊤) :
    Nontrivial q.ker := by
  by_contra hn
  have hle : Submodule.span ℝ (q.ker : Set V) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    intro x hx
    have he : (⟨x, hx⟩ : q.ker) = 0 := by
      by_contra hne
      exact hn ⟨⟨_, _, hne⟩⟩
    exact Submodule.mem_bot.mpr (congrArg (fun y : q.ker => (y : V)) he)
  rw [h] at hle
  exact top_ne_bot (le_antisymm hle bot_le)

theorem ker_basis_index_of_span_eq_top (q : V →+ Z)
    (h : Submodule.span ℝ (q.ker : Set V) = ⊤)
    (basis : Module.Basis ι ℤ q.ker) : Nonempty ι := by
  letI := ker_nontrivial_of_span_eq_top q h
  obtain ⟨x, hx⟩ := exists_ne (0 : q.ker)
  by_contra hempty
  apply hx
  apply basis.repr.injective
  ext i
  exact (hempty ⟨i⟩).elim

theorem lattice_two_point_of_span_eq_top [Module ℚ V] (q : V →+ Z)
    (h : Submodule.span ℝ (q.ker : Set V) = ⊤)
    (basis : Module.Basis ι ℤ q.ker) :
    ∃ z : Z, z ≠ 0 ∧ (2 : ℕ) • z = 0 := by
  obtain ⟨i⟩ := ker_basis_index_of_span_eq_top q h basis
  exact lattice_two_point q basis i

end Q484.Curve
