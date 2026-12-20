import Q484.MixedSlots.ThreeShiftReduction
import Q484.Crystal.ExceptionNeroSquareAct

namespace Q484.MixedSlots
open Q484.Crystal MvPolynomial

variable {d : ℕ} {K : Type} [CommRing K]

/-- Intertwining on the three transported columns and identity on the remaining
coordinates determine the whole matrix. -/
theorem threeShiftAssemble
    (E : Fin 3 → Matrix (Fin d) (Fin 2) K)
    (P : Fin 3 → Matrix (Fin 2) (Fin d) K)
    (B : Matrix (Fin 2) (Fin 2) K) (V : Matrix (Fin d) (Fin d) K)
    (act : ∀ a, V * E a = E a * B)
    (fixed : V * (1 - ∑ a, E a * P a) = 1 - ∑ a, E a * P a) :
    V = neroSquareBlock E P (fun _ => B) := by
  have h : ∀ a, E a * (B - 1) * P a = V * (E a * P a) - E a * P a := by
    intro a
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, ← act, Matrix.mul_assoc V]
  rw [neroSquareBlock]
  simp only [h, Finset.sum_sub_distrib, ← Matrix.mul_sum]
  rw [Matrix.mul_sub, Matrix.mul_one] at fixed
  exact sub_eq_iff_eq_add.mp fixed |>.trans (by abel)

variable {G Γ : Type} [Group G] {N ℓ : ℕ} [Fact ℓ.Prime]

theorem threeShiftJointWitness
    (g : G →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ) (hd : ℓ ∣ N)
    (restrict : Γ → G)
    (E : Fin 3 → Matrix (Fin d) (Fin 2) (ZMod ℓ))
    (P : Fin 3 → Matrix (Fin 2) (Fin d) (ZMod ℓ))
    (ρ : Γ → Matrix (Fin 2) (Fin 2) (ZMod ℓ))
    (fixed : Γ → Prop)
    (act : ∀ γ a, (threeShiftMatrix g hd (restrict γ)).val * E a = E a * ρ γ)
    (rest : ∀ γ, fixed γ → (threeShiftMatrix g hd (restrict γ)).val *
      (1 - ∑ a, E a * P a) = 1 - ∑ a, E a * P a)
    (D : Matrix (Fin d) (Fin d) (MvPolynomial (Fin 5) ℤ))
    (w : Fin 5 → ℤ) (c : ZMod ℓ)
    (clear : (D.map (eval w)).map (Int.castRingHom (ZMod ℓ)) =
      c • neroSquareBlock E P (fun _ => fiveShears (fun i => (w i : ZMod ℓ))))
    (lift : ∃ γ, ρ γ = fiveShears (fun i => (w i : ZMod ℓ)) ∧ fixed γ) :
    ∃ (γ : G) (M : Matrix (Fin d) (Fin d) (ZMod ℓ)) (b : ZMod ℓ),
      (D.map (eval w)).map (Int.castRingHom (ZMod ℓ)) = b • M ∧
      ∀ k : ℕ, ∀ v, threeShiftRho g hd k γ v = (Q484.General.tensorMatrix k M).mulVec v := by
  obtain ⟨γ,hγ,hf⟩ := lift
  apply threeShiftWitness g hd D w
  refine ⟨restrict γ,c,?_⟩
  have eq := threeShiftAssemble E P (ρ γ) _ (act γ) (rest γ hf)
  rw [hγ] at eq
  exact clear.trans (congrArg (fun M => c • M) eq.symm)

#print axioms threeShiftAssemble
#print axioms threeShiftJointWitness
end Q484.MixedSlots
