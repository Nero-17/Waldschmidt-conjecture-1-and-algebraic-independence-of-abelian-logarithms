import Mathlib

open Filter Topology

namespace Q484.Curve

variable {V Z : Type*} [AddCommGroup V] [TopologicalSpace V] [AddCommGroup Z]

theorem kernel_sequence_eventually_zero (q : V →+ Z)
    (isolated : ∀ᶠ v in 𝓝 (0 : V), q v = 0 → v = 0)
    (x : ℕ → V) (hx : ∀ n, q (x n) = 0)
    (hlim : Tendsto x atTop (𝓝 0)) :
    ∀ᶠ n in atTop, x n = 0 :=
  (hlim.eventually isolated).mono (fun n h => h (hx n))

theorem no_nonzero_kernel_sequence (q : V →+ Z)
    (isolated : ∀ᶠ v in 𝓝 (0 : V), q v = 0 → v = 0)
    (x : ℕ → V) (hx : ∀ n, q (x n) = 0) (hne : ∀ n, x n ≠ 0) :
    ¬ Tendsto x atTop (𝓝 0) := by
  intro hlim
  obtain ⟨n, hn⟩ := (kernel_sequence_eventually_zero q isolated x hx hlim).exists
  exact hne n hn

theorem no_nonzero_kernel_sequence_of_open (q : V →+ Z)
    (isolated : IsOpen ({0} : Set q.ker))
    (x : ℕ → V) (hx : ∀ n, q (x n) = 0) (hne : ∀ n, x n ≠ 0) :
    ¬ Tendsto x atTop (𝓝 0) := by
  intro hlim
  let y : ℕ → q.ker := fun n => ⟨x n, hx n⟩
  have hy : Tendsto y atTop (𝓝 (0 : q.ker)) := by
    rw [tendsto_subtype_rng]
    exact hlim
  obtain ⟨n, hn⟩ := (hy.eventually (isolated.mem_nhds (Set.mem_singleton 0))).exists
  exact hne n (congrArg Subtype.val (show y n = 0 from hn))

end Q484.Curve
