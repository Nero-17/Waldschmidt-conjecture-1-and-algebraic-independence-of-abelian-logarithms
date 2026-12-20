import Q484.Crystal.ExceptionDeuringReductionN7
namespace Q484.Crystal.NeroFirstCopy

theorem firstJointReduction25 {O O₂ M M₂ k K : Type*}
    [CommRing O] [CommRing O₂] [Field M] [Field M₂] [Field k] [Field K]
    [Algebra O M] [Algebra O₂ M₂] [Algebra k K]
    {R S : Subalgebra O M} {R₂ S₂ : Subalgebra O₂ M₂} {A B : Subalgebra k K}
    (y : M) (y₂ : M₂) (Y : K) (f : R →+* A) (g : S →+* B)
    (f₂ : R₂ →+* A) (g₂ : S₂ →+* B)
    (compat : ∀ (n : ℕ) (a : R) (b : S), (a : M) = y ^ n * (b : M) →
      (f a : K) = Y ^ n * (g b : K))
    (compat₂ : ∀ (n : ℕ) (a : R₂) (b : S₂), (a : M₂) = y₂ ^ n * (b : M₂) →
      (f₂ a : K) = Y ^ n * (g₂ b : K)) :
    ∃ (red : M → K) (red₂ : M₂ → K),
      (∀ a : R, red a.val = (f a : K)) ∧ (∀ a : S, red a.val = (g a : K)) ∧
      (∀ a : R₂, red₂ a.val = (f₂ a : K)) ∧ (∀ a : S₂, red₂ a.val = (g₂ a : K)) ∧
      ∀ (d e : R) (b : S) (d₂ e₂ : R₂) (b₂ : S₂),
        f d = f₂ d₂ → g b = g₂ b₂ → f e = f₂ e₂ →
        red b.val = red₂ b₂.val ∧ red e.val = red₂ e₂.val ∧ red d.val = red₂ d₂.val := by
  obtain ⟨red,ha,hb⟩ := firstDeuringReductionN7 y Y f g compat
  obtain ⟨red₂,ha₂,hb₂⟩ := firstDeuringReductionN7 y₂ Y f₂ g₂ compat₂
  refine ⟨red,red₂,ha,hb,ha₂,hb₂,?_⟩
  intro d e b d₂ e₂ b₂ hd hB he
  simp only [ha,hb,ha₂,hb₂,hd,hB,he,and_self]
#print axioms firstJointReduction25
end Q484.Crystal.NeroFirstCopy
