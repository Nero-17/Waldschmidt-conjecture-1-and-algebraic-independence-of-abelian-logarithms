import JRealPrimeSpan
namespace Q484.N13
open Module

theorem prime_dvd_of_moved_complement {p : ℕ} [Fact p.Prime]
    {G V : Type} [AddCommGroup G] [AddCommGroup V]
    [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (S B : AddSubgroup G) (g : G ≃+ G) (π : G →+ V) (hπ : Function.Surjective π)
    (γ : V ≃ₗ[ZMod p] V) (hγ : ∀ x, π (g x) = γ (π x))
    (X Y : Submodule (ZMod p) V) (hS : ∀ x ∈ S, π x ∈ X)
    (hB : ∀ x ∈ B, π x ∈ Y) (hc : IsCompl X Y)
    (hmeet : X.map γ.toLinearMap ⊓ Y ≠ ⊥) :
    p ∣ (S.map g.toAddMonoidHom ⊔ B).index := by
  classical
  rw [Q484.N13Relabel.transport_index]
  let ρ := π.comp g.toAddMonoidHom
  apply prime_dvd_of_missing_reduction S B g ρ
  have hle : Submodule.span (ZMod p)
      (ρ '' (S : Set G) ∪ (ρ ∘ g.symm) '' (B : Set G)) ≤ X.map γ.toLinearMap ⊔ Y := by
    apply Submodule.span_le.mpr
    rintro v (⟨x,hx,rfl⟩ | ⟨b,hb,rfl⟩)
    · apply (show X.map γ.toLinearMap ≤ X.map γ.toLinearMap ⊔ Y from le_sup_left)
      exact ⟨π x, hS x hx, (hγ x).symm⟩
    · apply (show Y ≤ X.map γ.toLinearMap ⊔ Y from le_sup_right)
      change π (g (g.symm b)) ∈ Y
      rw [g.apply_symm_apply]
      exact hB b hb
  by_contra! hall
  have htop : X.map γ.toLinearMap ⊔ Y = ⊤ := by
    apply top_unique
    intro v _
    obtain ⟨x,rfl⟩ := hπ v
    have hm := hle (hall (g.symm x))
    change π (g (g.symm x)) ∈ X.map γ.toLinearMap ⊔ Y at hm
    rwa [g.apply_symm_apply] at hm
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq X Y
  rw [hc.sup_eq_top, hc.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hdim
  have hmap := (X.equivMapOfInjective γ.toLinearMap γ.injective).finrank_eq
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (X.map γ.toLinearMap) Y
  rw [htop, finrank_top, ← hmap, ← hdim] at hsum
  have hzero : finrank (ZMod p) ↥(X.map γ.toLinearMap ⊓ Y : Submodule (ZMod p) V) = 0 := by omega
  exact hmeet (Submodule.finrank_eq_zero.mp hzero)
end Q484.N13
