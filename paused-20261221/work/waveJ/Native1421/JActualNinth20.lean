import JActualEighth20
namespace Q484.Height
variable {p : ℕ} [Fact p.Prime] {M Y V I : Type}
    [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup Y] [Module ℤ_[p] Y]
    [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
    [IsScalarTower ℤ_[p] ℚ_[p] V] [DecidableEq I]

theorem fine20AxesDenseChart (j : M →ₗ[ℤ_[p]] V) (φ : M →ₗ[ℤ_[p]] Y)
    (log : Y →ₗ[ℤ_[p]] ℚ_[p]) (f : V →ₗ[ℚ_[p]] ℚ_[p])
    (comm : ∀ x, f (j x) = log (φ x))
    (clear : ∀ v, ∃ (a : ℤ_[p]) (x : M), a ≠ 0 ∧ j x = a • v)
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] [CompactSpace Y]
    (U : Submodule ℤ_[p] Y) (hu : IsOpen (U : Set Y))
    {G : Type} [AddCommGroup G] (ι : G →+ Y) (dense : DenseRange ι)
    (w : ℚ_[p] → ℚ_[p]) (hw : w 0 = 0)
    (coord : Y → ℚ_[p]) (zero : ∀ y ∈ U, coord y = 0 → y = 0)
    (hc : Continuous coord) (hl : Continuous (fun y => w (log y)))
    (agree : ∀ g, ι g ∈ U → coord (ι g) = w (log (ι g)))
    (π : LinearMap.ker φ →ₗ[ℤ_[p]] (I → ℤ_[p]))
    (proj : V →ₗ[ℚ_[p]] (I → ℚ_[p]))
    (compat : ∀ x : LinearMap.ker φ, ∀ i,
      algebraMap ℤ_[p] ℚ_[p] (π x i) = proj (j x.val) i)
    (b : Module.Basis (Option I) ℚ_[p] V) (last : f (b none) ≠ 0)
    (drop : proj (b none) = 0)
    (axes : ∀ i, proj (b (some i)) = Pi.single i 1) :
    ∀ i, ∃ x : LinearMap.ker φ, π x i ≠ 0 ∧ ∀ k, k ≠ i → π x k = 0 := by
  have hclosed : IsClosed ((U : Set Y)ᶜ ∪ {y : Y | coord y = w (log y)}) :=
    hu.isClosed_compl.union (isClosed_eq hc hl)
  have hr : Set.range ι ⊆ (U : Set Y)ᶜ ∪ {y : Y | coord y = w (log y)} := by
    rintro _ ⟨g,rfl⟩
    by_cases hg : ι g ∈ U
    · exact Or.inr (agree g hg)
    · exact Or.inl hg
  refine fine20AxesOpenChart j φ log f comm clear U hu w hw ?_ π proj compat b last drop axes
  intro y hy hne
  have he : coord y = w (log y) := (closure_minimal hr hclosed (dense y)).resolve_left
    (fun h => h hy)
  have hn : w (log y) ≠ 0 := fun hz => hne (zero y hy (he.trans hz))
  exact ⟨-1 / w (log y), by field_simp [hn]⟩
end Q484.Height

