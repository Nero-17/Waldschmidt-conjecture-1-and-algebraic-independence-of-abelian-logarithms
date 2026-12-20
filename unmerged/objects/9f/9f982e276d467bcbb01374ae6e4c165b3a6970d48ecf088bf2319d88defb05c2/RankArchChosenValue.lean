import Q484.HeightFull.RankArchSigmaValue
namespace Q484.Height.SigmaExtension
theorem rankArchChosenValue {B B' L J : Type} [AddCommGroup B] [AddCommGroup B']
    [Field L] [Algebra L ℂ] (D : SigmaExtension B L) (S : ℂ → ℂ) (logF : B → ℂ)
    (q : J → B) {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
    (ψ : B ≃+ B') (exp : ℂ →+ B')
    (exactness : ∀ z, exp z = 0 ↔ ∃ a, Λ a = z)
    (law : ∀ a, exp (logF a) = ψ a)
    (realize : ∀ a b c, algebraMap L ℂ ((D.μ a b c).toMul : L) =
      sigmaMultiply S (logF a) (logF b) (logF c)) :
    let baseC := fun j => ψ.toAddMonoidHom.comp (D.projection (q j))
    let value := fun j => D.rankArchValue S logF (q j)
    (∀ j, Function.Surjective (baseC j)) ∧
    (∀ j, value j 0 0 = 1) ∧
    (∀ j y z, exp z = baseC j y → value j y z ≠ 0) ∧
    (∀ j y z, exp z = baseC j y →
      ∀ a, value j y (z + Λ a) = value j y z * Complex.exp (-(quasi a * logF (q j)))) ∧
    (∀ (_ : J) (_ : ℂ), Differentiable ℂ (fun _ : ℂ => (1 : ℂ))) ∧
    ∀ j y x z w, exp z = baseC j y → exp w = baseC j x →
      value j (y+x) (z+w) = value j y z * value j x w * 1 := by
  intro baseC value
  refine ⟨?_,fun j => D.rankArchValue_unit S logF (q j) h,
    fun j y z _ => D.rankArchValue_nz S logF (q j) h y z,
    fun j y z _ => D.rankArchValue_shift S logF (q j) h y z,
    fun _ _ => differentiable_const _,?_⟩
  · intro j b
    exact ⟨D.zeroSection (q j) (ψ.symm b),ψ.apply_symm_apply b⟩
  · intro j y x z w hz hw
    exact D.rankArchValue_mul S logF (q j) h ψ.toAddMonoidHom exp exactness law realize y x z w hz hw

#print axioms rankArchChosenValue
end Q484.Height.SigmaExtension
