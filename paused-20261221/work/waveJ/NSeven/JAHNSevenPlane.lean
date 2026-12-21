import JADNSevenPaper

namespace Q484.Curve
open Module Submodule

-- The same plane is used for every row of the stacked block (4645–4652).
theorem n7_hit_plane_common_kernel
    {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [CharZero K]
    (t : K) (ht : Transcendental F t) (h : Algebra.trdeg F K ≤ 1)
    (D : Derivation F K K) (hd : D t = 1) (φ : K →+* L)
    {V : Type*} [AddCommGroup V] [Module F V]
    (pull : Module.Dual F V →ₗ[F] Module.Dual K (Derivation F K K))
    {ρ : Type*} {a : ℕ} (w : ρ → Fin a → Module.Dual F V)
    (plane : Submodule L (Fin a → L)) :
    (∀ r i, φ (pull (w r i) D) = 0 ↔ pull (w r i) = 0) ∧
    ((∀ r, (fun i => φ (pull (w r i) D)) ∈
        ⨅ ℓ : plane.dualAnnihilator, LinearMap.ker ℓ.val) ↔
      Submodule.span L (Set.range (fun r i => φ (pull (w r i) D))) ≤ plane) := by
  refine ⟨fun r i => (n7_same_derivation_common_kernels t ht h D hd φ pull
    (w r) (w r)).1 (w r i), ?_⟩
  let common : Submodule L (Fin a → L) :=
    ⨅ ℓ : plane.dualAnnihilator, LinearMap.ker ℓ.val
  have incl : plane ≤ common := by
    refine le_iInf fun ℓ => ?_
    have hl := ℓ.property
    rw [Submodule.mem_dualAnnihilator] at hl
    exact fun y hy => LinearMap.mem_ker.mpr (hl y hy)
  have ann : plane.dualAnnihilator = common.dualAnnihilator := by
    apply le_antisymm
    · intro ℓ hℓ
      rw [Submodule.mem_dualAnnihilator]
      intro y hy
      have hk : common ≤ LinearMap.ker ℓ :=
        iInf_le (fun l : plane.dualAnnihilator => LinearMap.ker l.val) ⟨ℓ, hℓ⟩
      exact LinearMap.mem_ker.mp (hk hy)
    · intro ℓ hℓ
      rw [Submodule.mem_dualAnnihilator] at hℓ ⊢
      exact fun y hy => hℓ y (incl hy)
  have eq : plane = common := by
    apply Submodule.eq_of_le_of_finrank_eq incl
    have h₁ := Subspace.finrank_add_finrank_dualAnnihilator_eq plane
    have h₂ := Subspace.finrank_add_finrank_dualAnnihilator_eq common
    rw [ann] at h₁
    omega
  rw [Submodule.span_le]
  constructor
  · intro hz y hy
    obtain ⟨r, rfl⟩ := hy
    exact (le_of_eq eq.symm : common ≤ plane) (hz r)
  · intro hs r
    exact incl (hs ⟨r, rfl⟩)

end Q484.Curve
