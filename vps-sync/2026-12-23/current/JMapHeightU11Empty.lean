import Q484.MixedFull.ZeroReadout
import Q484.Mixed.Period
namespace Q484.Mixed
open scoped BigOperators
variable {I T K L : Type} [Field K] [Field L] [Algebra K L]
    [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T]

theorem u11_empty_abelian [IsEmpty I] (x : I → L) (y : T → L)
    (Ω : Matrix I I L) (τ : L) (a : I → L) (b : T → L) :
    (AlgebraicIndependent K (Sum.elim x y) ↔ AlgebraicIndependent K y) ∧
    period (T := T) Ω τ = τ • (1 : Matrix (I ⊕ T) (I ⊕ T) L) ∧
    (∏ i, a i) * (∏ t, b t) = ∏ t, b t := by
  refine ⟨empty_abelian_readout_iff x y, ?_, by simp⟩
  ext i j
  exact period_empty Ω τ i j

theorem u11_empty_torus [IsEmpty T] (x : I → L) (y : T → L)
    (Ω : Matrix I I L) (τ : L) (a : I → L) (b : T → L) :
    (AlgebraicIndependent K (Sum.elim x y) ↔ AlgebraicIndependent K x) ∧
    (∀ i j : I, period (T := T) Ω τ (.inl i) (.inl j) = Ω i j) ∧
    (∏ i, a i) * (∏ t, b t) = ∏ i, a i := by
  refine ⟨?_, fun i j => rfl, by simp⟩
  constructor
  · intro h
    exact h.comp (Sum.inl : I → I ⊕ T) (fun _ _ e => Sum.inl.inj e)
  · intro h
    let r : I ⊕ T → I := Sum.elim id isEmptyElim
    have hr : Function.LeftInverse (Sum.inl : I → I ⊕ T) r := by
      rintro (i | t)
      · rfl
      · exact isEmptyElim t
    have he : Sum.elim x y = x ∘ r := by
      funext s
      cases s with
      | inl i => rfl
      | inr t => exact isEmptyElim t
    rw [he]
    exact h.comp r hr.injective
end Q484.Mixed
