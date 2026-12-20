import Q484.Crystal.FullLevel
import Q484.CrystalFull.Deuring72Neron
namespace Q484.CrystalFull
open Q484.Crystal

theorem descend72MarkN7 {E D : Type*} [AddCommGroup E] [AddCommGroup D]
    {ℓ : ℕ} [NeZero ℓ] (f : E →+ D) (β : E →+ E)
    (sur : Function.Surjective f) (onto : Function.Surjective β)
    (ker : ∀ x, f x = 0 ↔ β x = 0)
    (i : LevelPlane ℓ →+ E) (inj : Function.Injective i)
    (basis : ∀ x, ℓ • x = (0 : E) ↔ ∃ v, i v = x)
    (C : LevelPlane ℓ ≃ₗ[ZMod ℓ] LevelPlane ℓ)
    (hC : ∀ v, β (i v) = i (C v)) :
    ∃! h : D ≃+ E, (∀ x, h (f x) = β x) ∧
      (∀ v, h (adjustedLevel f i C v) = i v) ∧
      Function.Injective (adjustedLevel f i C) ∧
      ∀ y, ℓ • y = (0 : D) ↔ ∃ v, adjustedLevel f i C v = y := by
  obtain ⟨h,hf⟩ := deuring72_neron_quotient f β sur onto ker
  have mark := adjustedLevel_eq f i C β h hf hC
  refine ⟨h,⟨hf,mark,?_,?_⟩,?_⟩
  · intro v w hv
    apply inj
    rw [← mark v,← mark w,hv]
  · intro y
    rw [← h.injective.eq_iff,map_nsmul,map_zero,basis]
    exact exists_congr fun v => by rw [← mark v,h.injective.eq_iff]
  · intro g hg
    ext y
    obtain ⟨x,rfl⟩ := sur y
    exact (hg.1 x).trans (hf x).symm

#print axioms descend72MarkN7
end Q484.CrystalFull
