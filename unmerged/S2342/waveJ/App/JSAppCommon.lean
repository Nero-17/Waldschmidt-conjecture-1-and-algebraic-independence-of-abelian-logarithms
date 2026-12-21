import JMAppFinite
namespace Q484.Unnumbered20
open Filter Q484.Tensor
theorem commonFiniteThreshold {α ι : Type*} {l : Filter α}
    {P : α → Prop} {Q : ι → α → Prop} (s : Finset ι)
    (hP : ∀ᶠ t in l, P t)
    (hQ : ∀ i ∈ s, ∀ᶠ t in l, Q i t) :
    ∀ᶠ t in l, P t ∧ ∀ i ∈ s, Q i t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hP.mono fun t ht => ⟨ht, by simp⟩
  | @insert i s hi ih =>
    have hrest := ih (fun j hj => hQ j (Finset.mem_insert_of_mem hj))
    filter_upwards [hrest, hQ i (Finset.mem_insert_self i s)] with t ht hit
    refine ⟨ht.1, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hit
    · exact ht.2 j hj

theorem commonRectangleAndGrid {I : Type} (κ : I → Type)
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (s : Finset I) (m : ℕ → ℕ) (z : ℕ → ℤ) (grid : ℕ → Finset ℤ)
    (P : ℕ → Prop) (hrect : ∀ᶠ t in atTop, P t)
    (hz : ∀ᶠ t in atTop, z t ∈ grid t ∧ ∀ i ∈ s, ¬ appASamplePass (κ i) (m t) (z t)) :
    ∀ᶠ t in atTop, (P t ∧ z t ∈ grid t) ∧ ∀ i ∈ s, ¬ appASamplePass (κ i) (m t) (z t) :=
  commonFiniteThreshold s (hrect.and (hz.mono fun _ ht => ht.1))
    (fun i hi => hz.mono fun _ ht => ht.2 i hi)
end Q484.Unnumbered20
