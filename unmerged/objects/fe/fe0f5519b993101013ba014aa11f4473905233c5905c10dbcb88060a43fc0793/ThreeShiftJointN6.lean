import Q484.MixedSlots.ThreeShiftReduction
import Q484.Crystal.ExceptionNeroSquareAct

namespace Q484.MixedSlots
open Q484.Crystal MvPolynomial

variable {A I : Type} [Fintype A] {d : ℕ} {K : Type} [CommRing K]

/-- Intertwining on all transported columns and identity on the remaining
coordinates determine the whole matrix. -/
theorem threeShiftAssembleN6
    (E : A → Matrix (Fin d) (Fin 2) K)
    (P : A → Matrix (Fin 2) (Fin d) K)
    (B : A → Matrix (Fin 2) (Fin 2) K) (V : Matrix (Fin d) (Fin d) K)
    (act : ∀ a, V * E a = E a * B a)
    (fixed : V * (1 - ∑ a, E a * P a) = 1 - ∑ a, E a * P a) :
    V = 1 + ∑ a, E a * (B a - 1) * P a := by
  have h : ∀ a, E a * (B a - 1) * P a = V * (E a * P a) - E a * P a := by
    intro a
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, ← act, Matrix.mul_assoc V]

  simp only [h, Finset.sum_sub_distrib, ← Matrix.mul_sum]
  rw [Matrix.mul_sub, Matrix.mul_one] at fixed
  exact sub_eq_iff_eq_add.mp fixed |>.trans (by abel)

variable {G Γ : Type} [Group G] {N ℓ : ℕ} [Fact ℓ.Prime]

theorem threeShiftJointWitnessN6
    (g : G →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ) (hd : ℓ ∣ N)
    (restrict : Γ → G)
    (E : A → Matrix (Fin d) (Fin 2) (ZMod ℓ))
    (P : A → Matrix (Fin 2) (Fin d) (ZMod ℓ))
    (tag : A → I) (ρ : Γ → I → Matrix (Fin 2) (Fin 2) (ZMod ℓ))
    (fixed : Γ → Prop)
    (act : ∀ γ a, (threeShiftMatrix g hd (restrict γ)).val * E a = E a * ρ γ (tag a))
    (rest : ∀ γ, fixed γ → (threeShiftMatrix g hd (restrict γ)).val *
      (1 - ∑ a, E a * P a) = 1 - ∑ a, E a * P a)
    (D : Matrix (Fin d) (Fin d) (MvPolynomial (I × Fin 5) ℤ))
    (w : I × Fin 5 → ℤ) (c : ZMod ℓ)
    (clear : (D.map (eval w)).map (Int.castRingHom (ZMod ℓ)) =
      c • (1 + (∑ a, E a * (fiveShears (fun i => (w (tag a,i) : ZMod ℓ)) - 1) * P a)))
    (lift : ∃ γ, ρ γ = (fun j => fiveShears (fun i => (w (j,i) : ZMod ℓ))) ∧ fixed γ) :
    ∃ (γ : G) (M : Matrix (Fin d) (Fin d) (ZMod ℓ)) (b : ZMod ℓ),
      (D.map (eval w)).map (Int.castRingHom (ZMod ℓ)) = b • M ∧
      ∀ k : ℕ, ∀ v, threeShiftRho g hd k γ v = (Q484.General.tensorMatrix k M).mulVec v := by
  obtain ⟨γ,hγ,hf⟩ := lift
  apply threeShiftWitness g hd D w
  refine ⟨restrict γ,c,?_⟩
  have eq := threeShiftAssembleN6 E P (fun a => ρ γ (tag a)) _ (act γ) (rest γ hf)
  rw [hγ] at eq
  exact clear.trans (congrArg (fun M => c • M) eq.symm)

#print axioms threeShiftAssembleN6
#print axioms threeShiftJointWitnessN6
end Q484.MixedSlots


