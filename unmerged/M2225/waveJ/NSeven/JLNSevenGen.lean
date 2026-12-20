import Mathlib

namespace Q484.Main

universe u v w

/-- Uniqueness of a scalar extension with its specified map from the original
algebra. The two universal properties need only be tested against each other
and themselves. -/
theorem scalarExtensionIso {R S : Type u} {A : Type v} {B C : Type w}
    [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R S] [Algebra R A] [Algebra R B] [Algebra R C]
    [Algebra S B] [Algebra S C] [IsScalarTower R S B] [IsScalarTower R S C]
    (i : A →ₐ[R] B) (j : A →ₐ[R] C)
    (hB : ∀ (D : Type w) [CommRing D] [Algebra R D] [Algebra S D]
      [IsScalarTower R S D] (k : A →ₐ[R] D),
      ∃! f : B →ₐ[S] D, ∀ a, f (i a) = k a)
    (hC : ∀ (D : Type w) [CommRing D] [Algebra R D] [Algebra S D]
      [IsScalarTower R S D] (k : A →ₐ[R] D),
      ∃! f : C →ₐ[S] D, ∀ a, f (j a) = k a) :
    ∃ e : B ≃ₐ[S] C, ∀ a, e (i a) = j a := by
  obtain ⟨f, hf, _⟩ := hB C j
  obtain ⟨g, hg, _⟩ := hC B i
  have hgf : g.comp f = AlgHom.id S B := by
    apply (hB B i).unique
    · intro a
      change g (f (i a)) = i a
      rw [hf, hg]
    · intro a
      rfl
  have hfg : f.comp g = AlgHom.id S C := by
    apply (hC C j).unique
    · intro a
      change f (g (j a)) = j a
      rw [hg, hf]
    · intro a
      rfl
  have hleft : Function.LeftInverse g f := fun b =>
    DFunLike.congr_fun hgf b
  have hright : Function.RightInverse g f := fun c =>
    DFunLike.congr_fun hfg c
  exact ⟨AlgEquiv.ofBijective f ⟨hleft.injective, hright.surjective⟩, hf⟩

#print axioms scalarExtensionIso

end Q484.Main
