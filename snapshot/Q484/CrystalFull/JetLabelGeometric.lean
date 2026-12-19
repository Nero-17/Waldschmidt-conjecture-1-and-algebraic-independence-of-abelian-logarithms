import Q484.CrystalFull.JetLabelReduction
import Q484.CrystalFull.JetLabelCoeff

namespace Q484.CrystalFull
open Q484.Height Q484.Crystal
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {V I σ : Type} {N : ℕ}
    {k : V → Type} [∀ v, Field (k v)] [∀ v, DecidableEq (k v)]
    {E E₀ : WeierstrassCurve K}
    {D D₀ : ∀ v, WeierstrassCurve (k v)}
    (r : ∀ v, E.toAffine.Point →+ (D v).toAffine.Point)
    (r₀ : ∀ v, E₀.toAffine.Point →+ (D₀ v).toAffine.Point)
    (f : ∀ v, (D₀ v).toAffine.Point ≃+ (D v).toAffine.Point)
    (surj : ∀ v, Function.Surjective (r v)) (surj₀ : ∀ v, Function.Surjective (r₀ v))
    (div : ∀ v, Function.Bijective (fun z : (r v).ker => N • z))
    (div₀ : ∀ v, Function.Bijective (fun z : (r₀ v).ker => N • z))

include surj surj₀ div div₀ in
theorem jetLabelGeometric (offZero : Set I)
    (P : JetGrid N E₀.toAffine.Point offZero → MvPolynomial σ K) :
    ∃ (e : ∀ _ : V, killedBy N E.toAffine.Point ≃+ killedBy N E₀.toAffine.Point)
      (grid : ∀ _ : V, JetGrid N E.toAffine.Point offZero ≃ JetGrid N E₀.toAffine.Point offZero)
      (c : JetGrid N E₀.toAffine.Point offZero → (σ →₀ ℕ) → K),
      (∀ v x, f v (r₀ v (e v x).val) = r v x.val) ∧
      (∀ v x i, (grid v x).val i = e v (x.val i)) ∧
      (∀ v x d, (P (grid v x)).coeff d = c (grid v x) d) ∧
      (∀ v x, e v x = 0 ↔ x = 0) ∧
      (∀ v x y (n : ℤ), e v (x - n • y) = e v x - n • e v y) := by
  let a := fun v => jetReductionEquiv N (r v) (surj v) (div v)
  let a₀ := fun v => (jetReductionEquiv N (r₀ v) (surj₀ v) (div₀ v)).trans (jetMarkEquiv N (f v))
  refine ⟨fun v => jetLabel (a₀ v) (a v), fun v => jetLabelGrid (a₀ v) (a v) offZero,
    fun y d => (P y).coeff d, ?_, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun v => jetLabel_zero (a₀ v) (a v), fun v => jetLabel_shift (a₀ v) (a v)⟩
  intro v x
  exact congrArg Subtype.val (jetLabel_spec (a₀ v) (a v) x)

end
end Q484.CrystalFull
