import Q484.MixedSlots.ThreeShiftJointN6
import Q484.CrystalFull.ManySimultaneous
import Q484.CrystalFull.ManyFixed

namespace Q484.MixedSlots
open Q484.Height Q484.JointCrystal Q484.Crystal Q484.CrystalFull MvPolynomial
attribute [local instance] primeFact

theorem threeShiftJointLiftN6 {I A : Type} [DecidableEq I] [Fintype I] [Fintype A]
    {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    {W : Option I → WeierstrassCurve.Affine K} (b : ∀ i, CurveBetti (W i) L)
    (p : Nat.Primes) (hp : GoodPlace b p)
    {G : Type} [Group G] {d N : ℕ}
    (g : G →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ) (hd : p.val ∣ N)
    (restrict : (L ≃ₐ[K] L) → G)
    (E : A → Matrix (Fin d) (Fin 2) (ZMod p.val))
    (P : A → Matrix (Fin 2) (Fin d) (ZMod p.val))
    (tag : A → I)
    (act : ∀ γ a, (threeShiftMatrix g hd (restrict γ)).val * E a =
      E a * (b (some (tag a))).finiteMatrix p.val p.property.ne_zero γ)
    (rest : ∀ γ, reducedPair b p none γ = 1 → (threeShiftMatrix g hd (restrict γ)).val *
      (1 - ∑ a, E a * P a) = 1 - ∑ a, E a * P a)
    (D : Matrix (Fin d) (Fin d) (MvPolynomial (I × Fin 5) ℤ))
    (w : I × Fin 5 → ℤ) (c : ZMod p.val)
    (clear : (D.map (eval w)).map (Int.castRingHom (ZMod p.val)) =
      c • (1 + ∑ a, E a * (fiveShears (fun i => (w (tag a,i) : ZMod p.val)) - 1) * P a)) :
    ∃ (γ : G) (M : Matrix (Fin d) (Fin d) (ZMod p.val)) (u : ZMod p.val),
      (D.map (eval w)).map (Int.castRingHom (ZMod p.val)) = u • M ∧
      ∀ k : ℕ, ∀ v, threeShiftRho g hd k γ v = (Q484.General.tensorMatrix k M).mulVec v := by
  refine threeShiftJointWitnessN6 g hd restrict E P tag
    (fun γ i => (b (some i)).finiteMatrix p.val p.property.ne_zero γ)
    (fun γ => reducedPair b p none γ = 1) act rest D w c clear ?_
  obtain ⟨γ,hfix,hγ⟩ := many_simultaneous b p hp
    (fun j => fiveShears (fun i => (w (j,i) : ZMod p.val))) (fun _ => fiveShears_det _)
  refine ⟨γ,funext fun j => ?_,hfix⟩
  exact (reducedPair_matrix b p (some j) γ).symm.trans (hγ j)

#print axioms threeShiftJointLiftN6
end Q484.MixedSlots
