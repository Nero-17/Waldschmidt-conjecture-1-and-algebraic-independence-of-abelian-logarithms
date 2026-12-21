import JClosePrimeMeet
namespace Q484.N13
open Module

theorem prime_dvd_of_moved_witness {p : ℕ} [Fact p.Prime]
    {G V : Type} [AddCommGroup G] [AddCommGroup V]
    [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (S B : AddSubgroup G) (g : G ≃+ G) (π : G →+ V) (hπ : Function.Surjective π)
    (γ : V ≃ₗ[ZMod p] V) (hγ : ∀ x, π (g x) = γ (π x))
    (X Y : Submodule (ZMod p) V) (hS : ∀ x ∈ S, π x ∈ X)
    (hB : ∀ x ∈ B, π x ∈ Y) (hc : IsCompl X Y)
    (x : G) (hx : x ∈ S) (y : G) (hy : y ∈ B)
    (heq : π (g x) = π y) (hne : π y ≠ 0) :
    p ∣ (S.map g.toAddMonoidHom ⊔ B).index := by
  apply prime_dvd_of_moved_complement S B g π hπ γ hγ X Y hS hB hc
  intro hbot
  have hm : π y ∈ X.map γ.toLinearMap ⊓ Y :=
    ⟨⟨π x, hS x hx, (hγ x).symm.trans heq⟩, hB y hy⟩
  rw [hbot] at hm
  exact hne (by simpa using hm)
end Q484.N13
