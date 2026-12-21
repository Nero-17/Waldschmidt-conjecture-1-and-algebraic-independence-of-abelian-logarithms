import Mathlib
namespace Q484
theorem actual_seven_jet_cut {M : Type*} [AddCommMonoid M] {J T n : ℕ}
    (contributes : ℕ → ℕ → Prop) [DecidableRel contributes]
    (loss : ∀ d e, contributes d e → d ≤ e + T)
    (f : ℕ → ℕ → M) (s : Finset ℕ) (hn : n + T < J) :
    (∑ d ∈ s.filter (fun d => contributes d n), f d n) =
      ∑ d ∈ (s.filter (fun d => d < J)).filter (fun d => contributes d n), f d n := by
  have heq : s.filter (fun d => contributes d n) =
      (s.filter (fun d => d < J)).filter (fun d => contributes d n) := by
    ext d
    simp only [Finset.mem_filter]
    exact ⟨fun hd => ⟨⟨hd.1, (loss d n hd.2).trans_lt hn⟩, hd.2⟩,
      fun hd => ⟨hd.1.1, hd.2⟩⟩
  rw [heq]
end Q484
