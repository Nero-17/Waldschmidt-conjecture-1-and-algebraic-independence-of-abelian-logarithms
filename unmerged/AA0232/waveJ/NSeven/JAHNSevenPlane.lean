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
  rw [Submodule.span_le]
  constructor
  · intro hz y hy
    obtain ⟨r, rfl⟩ := hy
    apply (Submodule.forall_mem_dualAnnihilator_apply_eq_zero_iff plane _).mp
    intro ℓ hℓ
    exact LinearMap.mem_ker.mp ((Submodule.mem_iInf.mp (hz r)) ⟨ℓ, hℓ⟩)
  · intro hs r
    apply Submodule.mem_iInf.mpr
    intro ℓ
    apply LinearMap.mem_ker.mpr
    exact (Submodule.forall_mem_dualAnnihilator_apply_eq_zero_iff plane _).mpr
      (hs ⟨r, rfl⟩) ℓ.val ℓ.property

end Q484.Curve
