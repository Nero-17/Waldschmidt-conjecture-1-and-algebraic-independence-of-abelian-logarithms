import Q484.CrystalFull.Descend72MarkN7
namespace Q484.CrystalFull
open Q484.Crystal

theorem descend72RigidN7 {E D : Type*} [AddCommGroup E] [AddCommGroup D]
    {ℓ : ℕ} [NeZero ℓ] (f : E →+ D) (β : E →+ E)
    (sur : Function.Surjective f) (onto : Function.Surjective β)
    (ker : ∀ x, f x = 0 ↔ β x = 0)
    (i : LevelPlane ℓ →+ E) (inj : Function.Injective i)
    (basis : ∀ x, ℓ • x = (0 : E) ↔ ∃ v, i v = x)
    (C : LevelPlane ℓ ≃ₗ[ZMod ℓ] LevelPlane ℓ)
    (hC : ∀ v, β (i v) = i (C v)) (hℓ : 5 ≤ ℓ) :
    ∃ h : D ≃+ E, (∀ x, h (f x) = β x) ∧
      (∀ v, h (adjustedLevel f i C v) = i v) ∧
      ∀ k : D ≃+ E, (∀ v, k (adjustedLevel f i C v) = i v) →
      ∀ deg : (E →+ E) → ℕ,
      (∀ u : E ≃+ E, u = h.symm.trans k →
        deg (u.toAddMonoidHom + AddMonoidHom.id E) +
        deg (u.toAddMonoidHom - AddMonoidHom.id E) =
        2 * deg u.toAddMonoidHom + 2 * deg (AddMonoidHom.id E)) →
      deg (h.symm.trans k).toAddMonoidHom = 1 → deg (AddMonoidHom.id E) = 1 →
      (∀ g : E →+ E, g = (h.symm.trans k).toAddMonoidHom - AddMonoidHom.id E →
        g ≠ 0 → Finite g.ker ∧ Nat.card g.ker ≤ deg g) →
      k = h ∧ ∀ x, k (f x) = β x := by
  obtain ⟨h,hh,_⟩ := descend72MarkN7 f β sur onto ker i inj basis C hC
  refine ⟨h,hh.1,hh.2.1,?_⟩
  intro k hk deg para du di kernel
  exact fullLevel_identification hℓ i inj C f β h k hh.1 hC hk deg para du di kernel

#print axioms descend72RigidN7
end Q484.CrystalFull
