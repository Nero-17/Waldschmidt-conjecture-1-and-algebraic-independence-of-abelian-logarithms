import Q484.Stopping.Sampling
import Q484.JointCrystal.PairFiberDistinctN7
namespace Q484.JointCrystal
open Q484.Stopping

theorem pairFiberInverseN7 {d N m : ℕ} {F G : Type} [Group F] [Group G]
    [Fintype F] [Fintype G] [DecidableEq F] [DecidableEq G]
    (idx : F ↪ (Fin d → Fin N)) (χ : F → G →* ℂˣ)
    (H : Fin d → ℂ) (ann : (Fin d → ZMod N) → Prop)
    (hm : Fintype.card F = m * Fintype.card G)
    (hmul : ∀ a b g, χ (a * b) g = χ a g * χ b g)
    (hsep : ∀ g : G, g ≠ 1 → ∃ f : F, χ f g ≠ 1)
    (same : ∀ a b, χ a = χ b →
      ann (fun p => ((idx a p).val : ZMod N) - (idx b p).val))
    (separate : ∀ v : Fin d → ℤ, v ≠ 0 → (∀ p, |v p| < N) →
      ann (fun p => (v p : ZMod N)) → ∑ p, (v p : ℂ) * H p ≠ 0) :
    let x := fun a => ∑ p, ((idx a p).val : ℂ) * H p
    ∃ B : Matrix F (G × Fin m) ℂ,
      B * sampleJets χ x m = 1 ∧ sampleJets χ x m * B = 1 := by
  intro x
  apply sampleJets_invertible χ x m hm hmul hsep
  intro a b he hx
  let I := idx '' {t | χ t = χ a}
  have h := pairFiberDistinctN7 H I ann (by
    rintro _ ⟨c,hc,rfl⟩ _ ⟨e,he',rfl⟩
    exact same c e (Eq.trans hc (Eq.symm he'))) separate
  exact idx.injective (h (show idx a ∈ I from ⟨a,rfl,rfl⟩)
    (show idx b ∈ I from ⟨b,he.symm,rfl⟩) hx)
#print axioms pairFiberInverseN7
end Q484.JointCrystal
