import Mathlib

namespace Q484.N4Trace

theorem same_degree {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a : ι → ℕ) (b : κ → ℕ) (budget : ℕ)
    {P : ι → ℕ → Prop} {Q : κ → ℕ → Prop} {R : ℕ → Prop}
    (hf : ∀ v ∈ s, ∀ n > a v, P v n) (hc : ∀ v ∈ t, ∀ n > b v, Q v n)
    (hs : ∀ n > budget, R n) :
    ∀ n ≥ max budget (max (s.sup a) (t.sup b)) + 1,
      R n ∧ (∀ v ∈ s, P v n) ∧ (∀ v ∈ t, Q v n) := by
  intro n hn
  refine ⟨hs n (by omega), ?_, ?_⟩
  · intro v hv
    have h : a v ≤ s.sup a := Finset.le_sup hv
    exact hf v hv n (by omega)
  · intro v hv
    have h : b v ≤ t.sup b := Finset.le_sup hv
    exact hc v hv n (by omega)

end Q484.N4Trace
