import Q484.MixedSlots.ThreeShiftReduction

namespace Q484.MixedSlots
open Q484.Stopping

theorem threeGridNeroRelabel {G I : Type} [Group G] {d N : ℕ}
    (g : G →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (p : I → ℕ) (hd : ∀ i, p i ∣ N) (k : ℕ)
    (ρ : ∀ i, G →* (((Fin k → Fin d) → ZMod (p i)) ≃ₗ[ZMod (p i)]
      ((Fin k → Fin d) → ZMod (p i))))
    (localAction : ∀ i γ v, ρ i γ v =
      (Q484.General.tensorMatrix k ((g γ).val.map
        (ZMod.castHom (hd i) (ZMod (p i))))).mulVec v)
    (shift : (G → (Matrix (Fin d) (Fin d) (ZMod N))ˣ) → Prop)
    (direction : shift g ∨ shift (fun γ => g γ⁻¹)) :
    ∃ a : G → (Matrix (Fin d) (Fin d) (ZMod N))ˣ,
      (∀ γ i v, residueMap _ (hd i) (Q484.Tensor.tensorRelabel k (a γ) v) =
        ρ i γ (residueMap _ (hd i) v)) ∧
      (shift a ∨ shift (fun γ => a γ⁻¹)) := by
  refine ⟨g, ?_, direction⟩
  intro γ i v
  rw [threeShiftReduction, localAction]
  rfl

#print axioms threeGridNeroRelabel
end Q484.MixedSlots
