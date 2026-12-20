import Q484.HeightGrid.SitePaths
namespace Q484.HeightGrid
variable {F L V N X Y : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
  [Fintype N] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
theorem SitePaths.lowerWeight {places : Finset V} {t m : ℕ} {weight weight' : ℝ}
    {model : V → N → (F →ₐ[L] ℂ) → X → Y → ℂ}
    {value : (((Fin t → X) × (Fin t → Y)) → ℝ) → ℝ}
    {base overhead β : ℝ} (paths : Nonempty (SitePaths places t m weight model value base overhead β))
    (hw : weight' ≤ weight) :
    Nonempty (SitePaths places t m weight' model value base overhead β) := by
  obtain ⟨p⟩ := paths
  exact ⟨{p with hw := (add_le_add hw le_rfl).trans p.hw, hw' := hw.trans p.hw'}⟩
end Q484.HeightGrid

