import Q484.CrystalFull.Descend72MarkN7

namespace Q484.CrystalFull
open Q484.Crystal

theorem descend72MarkBasisN7 {E D : Type*} [AddCommGroup E] [AddCommGroup D]
    {ℓ : ℕ} [NeZero ℓ] (f : E →+ D) (β δ : E →+ E)
    (d : ℕ) (cop : Nat.Coprime d ℓ) (dual : ∀ x, δ (β x) = d • x)
    (sur : Function.Surjective f) (onto : Function.Surjective β)
    (ker : ∀ x, f x = 0 ↔ β x = 0)
    (i : LevelPlane ℓ →+ E) (inj : Function.Injective i)
    (basis : ∀ x, ℓ • x = (0 : E) ↔ ∃ v, i v = x) :
    ∃ C : LevelPlane ℓ ≃ₗ[ZMod ℓ] LevelPlane ℓ, (∀ v, β (i v) = i (C v)) ∧
      ∃! h : D ≃+ E, (∀ x, h (f x) = β x) ∧
        (∀ v, h (adjustedLevel f i C v) = i v) ∧
        Function.Injective (adjustedLevel f i C) ∧
        ∀ y, ℓ • y = (0 : D) ↔ ∃ v, adjustedLevel f i C v = y := by
  classical
  have lift : ∀ v, ∃ w, i w = β (i v) := by
    intro v
    apply (basis _).mp
    rw [← map_nsmul, (basis (i v)).mpr ⟨v, rfl⟩, map_zero]
  choose c hc using lift
  let A : LevelPlane ℓ →ₗ[ZMod ℓ] LevelPlane ℓ :=
    { toFun := c
      map_add' := by
        intro v w
        apply inj
        rw [hc, map_add, map_add, map_add, hc, hc]
      map_smul' := by
        intro a v
        change c (a • v) = a • c v
        have hs : ∀ w : LevelPlane ℓ, a • w = a.val • w := by
          intro w
          rw [← Nat.cast_smul_eq_nsmul (R := ZMod ℓ), ZMod.natCast_zmod_val]
        rw [hs, hs]
        apply inj
        rw [hc, map_nsmul, map_nsmul, map_nsmul, hc] }
  have hi : Function.Injective A := by
    intro v w e
    change c v = c w at e
    have he : β (i v) = β (i w) := by rw [← hc, ← hc, e]
    have hd : d • v = d • w := by
      apply inj
      rw [map_nsmul, map_nsmul, ← dual, ← dual, he]
    let u := ZMod.unitOfCoprime d cop
    have hu : (u : ZMod ℓ) • v = (u : ZMod ℓ) • w := by
      change (d : ZMod ℓ) • v = (d : ZMod ℓ) • w
      simpa only [Nat.cast_smul_eq_nsmul] using hd
    simpa only [smul_smul, Units.inv_mul, one_smul] using
      congrArg (fun x : LevelPlane ℓ => (↑(u⁻¹) : ZMod ℓ) • x) hu
  let C := LinearEquiv.ofBijective A (Finite.injective_iff_bijective.mp hi)
  have hC : ∀ v, β (i v) = i (C v) := fun v => (hc v).symm
  exact ⟨C, hC, descend72MarkN7 f β sur onto ker i inj basis C hC⟩

#print axioms descend72MarkBasisN7
end Q484.CrystalFull
