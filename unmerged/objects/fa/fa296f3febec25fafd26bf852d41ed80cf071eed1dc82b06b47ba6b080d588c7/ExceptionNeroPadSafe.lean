import Q484.Crystal.ExceptionNeroOrderedPad
import Q484.Crystal.ExceptionNeroPadAll
import Q484.Crystal.ExceptionNeroPureAll

namespace Q484.Crystal
variable {D P I Ω : Type} [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P]
    [Fintype Ω] {N : ℕ} {m : D → ℕ}

theorem exceptionNeroPadSafe (w : ℂ) (hw : w^2 = -3) (tag : P → Fin 4)
    (e : (Σ a : D ⊕ P, Fin (neroPadSize m a)) ≃ Fin N)
    (port : D ⊕ P → I)
    (c : Ω → ℂ) (φ : Ω → ∀ a, ((Fin (m a) → Fin 2) → ℂ) →ₗ[ℂ] ℂ)
    (S : Submodule ℂ ((I → NeroSL ℂ) → ℂ))
    (h : ∀ v : ∀ a, Fin (m a) → Fin 2 → ℂ,
      (fun g : I → NeroSL ℂ => ∑ ω, c ω * ∏ a, φ ω a (fun s =>
        ∏ k, (g (port (.inl a))).val.mulVec (v a k) (s k))) ∈ S) :
    LinearMap.range (neroOrderedRead (fun (_ : Unit) j => port (e.symm j).1)
      (fun _ => ∑ ω, c ω • neroBlockRow e (neroPadRows w tag (φ ω)))) ≤ S := by
  rintro _ ⟨x,rfl⟩
  have pure (u : Fin N → Fin 2 → ℂ) :
      (fun g : I → NeroSL ℂ => (∑ ω, c ω • neroBlockRow e (neroPadRows w tag (φ ω)))
        (fun r => ∏ j, (g (port (e.symm j).1)).val.mulVec (u j) (r j))) ∈ S := by
    let v (a : D) (k : Fin (m a)) := u (e ⟨.inl a,k⟩)
    let z (b : P) (k : Fin 2) := u (e ⟨.inr b,k⟩)
    convert S.smul_mem (∏ b, (z b 0 0 * z b 1 1 - z b 0 1 * z b 1 0)) (h v) using 1
    funext g
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      neroBlockRow_apply, Equiv.symm_apply_apply, Fintype.prod_sum_type, Pi.smul_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← mul_assoc, mul_comm _ (c ω * _)]
    exact congrArg (fun t => (c ω * ∏ a, φ ω a (fun s =>
      ∏ k, (g (port (.inl a))).val.mulVec (v a k) (s k))) * t)
      (exceptionNeroPadAll w hw tag (fun b => g (port (.inr b))) z)
  have hx := exceptionNeroPureAll (fun j => port (e.symm j).1)
    (∑ ω, c ω • neroBlockRow e (neroPadRows w tag (φ ω))) S pure (x ())
  convert hx using 1
  funext g
  simp [neroOrderedRead]

#print axioms exceptionNeroPadSafe
end Q484.Crystal

