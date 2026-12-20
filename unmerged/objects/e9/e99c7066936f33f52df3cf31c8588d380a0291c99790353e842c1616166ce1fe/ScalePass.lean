import Q484.Unnumbered20.FWScaleNext
import Q484.Unnumbered.AppASampleJoinN6

namespace Q484.Unnumbered20
open Q484.Tensor Filter Asymptotics Real
open scoped Classical

theorem fwScalePass {κ : Type} [Fintype κ] [DecidableEq κ]
    {ι : Type*} {l : Filter ι} {m : ι → ℕ} {z : ι → ℤ}
    (p : ∀ i, SmallNode κ (m i) (z i)
      ((2 : ℤ)^⌊(19/20 : ℝ) * (log (m i) / log 2)⌋₊ - 1))
    {D : ι → ℝ} (hD : ∀ᶠ i in l, 1 < D i)
    (hd : ∀ᶠ i in l, D i ≤ (((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index : ℝ))
    (hB : (fun i => log ((p i).B : ℝ)) =o[l] (fun i => log (D i))) :
    ∀ᶠ i in l, appASamplePass κ (m i) (z i) := by
  filter_upwards [fwScaleNext (H := fun i =>
    (2 : ℤ)^⌊(19/20 : ℝ) * (log (m i) / log 2)⌋₊ - 1) p hD hd hB] with i hi
  obtain ⟨_, q, _, _, _, _⟩ := hi
  exact Or.inr (Or.inr (Or.inl ⟨q⟩))

theorem sublatticePass {κ : Type} [Fintype κ] [DecidableEq κ]
    {m : ℕ} {z : ℤ} (p : SublatticeSideTest κ m z
      ((2 : ℤ)^⌊(19/20 : ℝ) * (log m / log 2)⌋₊ - 1)) :
    appASamplePass κ m z := Or.inl ⟨p⟩

#print axioms fwScalePass
#print axioms sublatticePass
end Q484.Unnumbered20
