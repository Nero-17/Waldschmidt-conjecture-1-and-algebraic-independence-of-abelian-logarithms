import Q484.Tensor.Relabel
import Q484.General.Tensor
import Q484.Stopping.ResidueMap

namespace Q484.MixedSlots
open Q484.Stopping
noncomputable section
variable {G : Type} [Group G] {d N ℓ : ℕ}

def threeShiftMatrix (g : G →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ) (hd : ℓ ∣ N) :
    G →* (Matrix (Fin d) (Fin d) (ZMod ℓ))ˣ :=
  let f : Matrix (Fin d) (Fin d) (ZMod N) →+* Matrix (Fin d) (Fin d) (ZMod ℓ) :=
    (ZMod.castHom hd (ZMod ℓ)).mapMatrix
  (Units.map f.toMonoidHom).comp g

def threeShiftRho (g : G →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ) (hd : ℓ ∣ N) (k : ℕ) :
    G →* (((Fin k → Fin d) → ZMod ℓ) ≃ₗ[ZMod ℓ] ((Fin k → Fin d) → ZMod ℓ)) where
  toFun γ := Q484.Tensor.tensorRelabel k (threeShiftMatrix g hd γ)
  map_one' := by
    apply LinearEquiv.ext
    intro v
    change (Q484.Tensor.tensorMatrix k (threeShiftMatrix g hd 1).val).mulVec v = v
    rw [map_one, Units.val_one, Q484.Tensor.tensorMatrix_one, Matrix.one_mulVec]
  map_mul' γ τ := by
    apply LinearEquiv.ext
    intro v
    change (Q484.Tensor.tensorMatrix k (threeShiftMatrix g hd (γ * τ)).val).mulVec v =
      (Q484.Tensor.tensorMatrix k (threeShiftMatrix g hd γ).val).mulVec
        ((Q484.Tensor.tensorMatrix k (threeShiftMatrix g hd τ).val).mulVec v)
    rw [map_mul, Units.val_mul, Q484.Tensor.tensorMatrix_mul, Matrix.mulVec_mulVec]

theorem threeShiftReduction (g : G →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (hd : ℓ ∣ N) (k : ℕ) (γ : G) (v : (Fin k → Fin d) → ZMod N) :
    residueMap _ hd (Q484.Tensor.tensorRelabel k (g γ) v) =
      threeShiftRho g hd k γ (residueMap _ hd v) := by
  let f := ZMod.castHom hd (ZMod ℓ)
  funext i
  change f ((Q484.General.tensorMatrix k (g γ).val).mulVec v i) =
    (Q484.General.tensorMatrix k ((g γ).val.map f)).mulVec (fun j => f (v j)) i
  rw [← Q484.General.tensorMatrix_map]
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]

theorem threeShiftWitness {θ : Type}
    (g : G →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ) (hd : ℓ ∣ N)
    (D : Matrix (Fin d) (Fin d) (MvPolynomial θ ℤ)) (w : θ → ℤ)
    (h : ∃ γ : G, ∃ c : ZMod ℓ,
      (D.map (MvPolynomial.eval w)).map (Int.castRingHom (ZMod ℓ)) =
        c • (g γ).val.map (ZMod.castHom hd (ZMod ℓ))) :
    ∃ (γ : G) (M : Matrix (Fin d) (Fin d) (ZMod ℓ)) (c : ZMod ℓ),
      (D.map (MvPolynomial.eval w)).map (Int.castRingHom (ZMod ℓ)) = c • M ∧
      ∀ k : ℕ, ∀ v, threeShiftRho g hd k γ v = (Q484.General.tensorMatrix k M).mulVec v := by
  obtain ⟨γ,c,hc⟩ := h
  exact ⟨γ, (g γ).val.map (ZMod.castHom hd (ZMod ℓ)), c, hc, fun _ _ => rfl⟩

#print axioms threeShiftReduction
#print axioms threeShiftWitness
end
end Q484.MixedSlots
