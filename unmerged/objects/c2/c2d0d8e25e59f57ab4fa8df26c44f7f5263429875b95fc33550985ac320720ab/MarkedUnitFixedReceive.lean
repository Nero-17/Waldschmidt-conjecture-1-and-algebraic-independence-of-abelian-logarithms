import Q484.HeightFull.MarkedUnitFixedData
namespace Q484.HeightFull
open Q484.Height.MarkedUnit Q484.Local Real NumberField
open scoped Classical
variable {K G : Type} [Field K] [CharZero K] [AddCommGroup G] {g₂ g₃ : K}
variable (p : G →+ (markedShort g₂ g₃).Point) (κ : p.ker ≃+ Additive Kˣ)
    (W : (markedShort g₂ g₃).Point → G) (hW : ∀ x, p (W x) = x)
    (a : Fin 4 → (markedShort g₂ g₃).Point)
    (d : Fin 4 → Fin 4 → Fin 4 → Fin 4 → (markedShort g₂ g₃).Point) (Y₀ : G)
theorem markedFixedReceive [NumberField K] (q : (markedShort g₂ g₃).Point)
    (t : Fin 3 → (markedShort g₂ g₃).Point) (Dset : Set (markedShort g₂ g₃).Point)
    (hD : Dset.Finite) (U : Type) [NormedField U] [CharZero U] :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (F : Type) [Field F] (σ : K →+* F) (τ : F →+* U),
      (∀ z, MarkedFixedUnit p κ W hW a d Y₀ z →
          |modulus (NumberField.place τ) (Units.map σ.toMonoidHom z)| ≤ D) ∧
      (∀ z, MarkedFixedValue q t Dset z → ‖τ (σ z)‖ ≤ exp D) := by
  letI := (markedFixedValue_finite q t Dset hD).to_subtype
  letI := (markedFixedUnit_finite p κ W hW a d Y₀).to_subtype
  let u : (K →ₐ[ℚ] U) × {z | MarkedFixedUnit p κ W hW a d Y₀ z} → ℝ :=
    fun e => |log ‖e.1 (e.2.val : K)‖|
  let v : (K →ₐ[ℚ] U) × {z | MarkedFixedValue q t Dset z} → ℝ :=
    fun e => ‖e.1 e.2.val‖
  obtain ⟨C,hC⟩ := (Set.finite_range u).bddAbove
  obtain ⟨B,hB⟩ := (Set.finite_range v).bddAbove
  refine ⟨max 0 (max C B),le_max_left _ _,?_⟩
  intro F _ σ τ
  let ρ := (τ.comp σ).toRatAlgHom
  constructor
  · intro z hz
    exact (show u (ρ,⟨z,hz⟩) ≤ C from hC ⟨_,rfl⟩).trans
      ((le_max_left C B).trans (le_max_right _ _))
  · intro z hz
    exact (show v (ρ,⟨z,hz⟩) ≤ B from hB ⟨_,rfl⟩).trans
      ((le_max_right C B).trans ((le_max_right 0 _).trans
        (by linarith [Real.add_one_le_exp (max 0 (max C B))])))

#print axioms markedFixedReceive
end Q484.HeightFull
