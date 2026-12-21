import Q484.Unnumbered.SixOutside
import Q484.Unnumbered.SixVandermonde
import Q484.Unnumbered.SixDimension

namespace Q484.Tensor
open Q484.Stopping

/-- The identity frame and the pivot at 1 in Appendix A. -/
theorem appANodeN6 (τ z H : ℂ) (hp : 1 + H ≠ 0) :
    let Φ := fun A : Matrix (Fin 3) (Fin 3) ℂ => A 1 1 - H * A 1 2
    let v := sepZ τ z - (Φ (sepZ τ z) / Φ (sepZ τ 1)) • sepZ τ 1
    Φ (sepZ τ 1) ≠ 0 ∧
    v = sepZ τ z - ((z^2 + H*z)/(1+H)) • sepZ τ 1 ∧
    v.transpose = v ∧ Φ v = 0 := by
  let Φ := fun A : Matrix (Fin 3) (Fin 3) ℂ => A 1 1 - H * A 1 2
  have eval (w : ℂ) : Φ (sepZ τ w) = w^2 + H*w := by
    simp [Φ, sepZ] <;> ring
  have pivot : Φ (sepZ τ 1) = 1 + H := by rw [eval,one_pow,mul_one]
  dsimp only
  have rat : Φ (sepZ τ z) / Φ (sepZ τ 1) = (z^2 + H*z)/(1+H) := by rw [eval z,pivot]
  obtain ⟨hs,hk⟩ := separation_sample_kernel τ z H hp
  refine ⟨fun h => hp (pivot.symm.trans h), ?_⟩
  have hv := congrArg (fun c : ℂ => sepZ τ z - c • sepZ τ 1) rat
  refine ⟨hv, ?_⟩
  exact (show ∀ A : Matrix (Fin 3) (Fin 3) ℂ,
    A = sepZ τ z - ((z^2 + H*z)/(1+H)) • sepZ τ 1 →
    A.transpose = A ∧ Φ A = 0 from fun A hA => by
      rw [hA]
      exact ⟨hs, sub_eq_zero.mpr hk⟩) _ hv

/-- The original sample, with no separate symmetry hypothesis. An explicit
ordered symmetric coordinate is missing from the complex comparison space. -/
theorem appANoncontainmentN6 {κ : Type} [Fintype κ] [DecidableEq κ]
    {N m n : ℕ} [NeZero N] (τ b : ℂ)
    (e : Option κ ≃ Fin 3 × Fin 3) (he : e none = (0,0))
    (a : Fin (n+1) → Option κ → ℤ)
    (lin : LinearIndependent ℂ (fun i => integralForm ℂ (a i)))
    (S T : AddSubgroup (Fin 3 × Fin 3 → ZMod N)) [Fintype S]
    (hT : ∀ X, sepInSpan a X → (fun i => (X (e.symm i) : ZMod N)) ∈ T)
    (U : Matrix (Multiplicative (Fin 3 × Fin 3 → ZMod N)) (Multiplicative S × Fin m) ℂ)
    (hU : U * sampleJets (latticePair S)
      (latticeNode (fun i : Fin 3 × Fin 3 => sepZ τ b i.1 i.2)) m = 1)
    (g : (Fin 3 × Fin 3 → ZMod N) ≃+ (Fin 3 × Fin 3 → ZMod N))
    (M : Matrix (Fin 3) (Fin 3) (ZMod N))
    (hg : ∀ x i j, g x (i,j) = ∑ k, ∑ l, M i k * M j l * x (k,l))
    (hi : 1 < (S.map g.toAddMonoidHom ⊔ T).index) :
    n ≤ 7 ∧ ∃ i j : Fin 3,
      integralForm ℂ (fun k => symmetricEntry i j (e k).1 (e k).2) ∉
        Submodule.span ℂ (Set.range fun l => integralForm ℂ (a l)) := by
  have hs : (sepZ τ b).transpose = sepZ τ b := by
    ext i j
    simp only [Matrix.transpose_apply, sepZ, Matrix.of_apply, mul_comm]
  have ho := six_outside S T (sepZ τ b) hs
    (sepConditioned_of_sampleJets S (sepZ τ b) U hU) g M hg hi
  refine ⟨sepSixDimension e a lin (sepSixOutside e he a T hT ho), ?_⟩
  by_contra! hall
  apply ho
  intro i j
  have h := hT _ (sepIntegralSpan a _ (hall i j))
  simpa only [Equiv.apply_symm_apply] using h

#print axioms appANodeN6
#print axioms appANoncontainmentN6
end Q484.Tensor
