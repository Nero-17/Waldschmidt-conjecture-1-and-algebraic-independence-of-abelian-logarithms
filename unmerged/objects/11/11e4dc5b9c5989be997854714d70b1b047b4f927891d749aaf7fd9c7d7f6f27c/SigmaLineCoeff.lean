import Q484.HeightFull.SigmaExtension
open scoped NumberField
namespace Q484.Height

namespace SigmaExtension
variable {A L H : Type} [AddCommGroup A] [Field L] [Algebra L ℂ] [AddCommGroup H]
  (E : SigmaExtension A L) {S : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ}
  (h : SigmaPeriods S Λ quasi) (log : A → ℂ)
  (value : ∀ a b c, algebraMap L ℂ ((E.μ a b c).toMul : L) =
    sigmaMultiply S (log a) (log b) (log c))
  (b : A) (p : H →+ A) (r : H → Additive Lˣ)
  (lift : H → ℂ → ℂ → ℂ → Prop)
  (lifts : ∀ y, ∃ z t γ, lift y z t γ)
  (add : ∀ y z t γ y' z' t' γ', lift y z t γ → lift y' z' t' γ' →
    lift (y+y') (z+z') (t+t') (γ+γ'))
  (period : ∀ y z t γ, lift y z t γ → ∃ a, z = log (p y) + Λ a)

include h lifts add period in
theorem lineChart
    (chart : ∀ y z t γ, lift y z t γ →
      algebraMap L ℂ ((r y).toMul : L) * sigmaInverse S z (log b) =
        Complex.exp (γ - t * log b)) (y y' : H) :
    algebraMap L ℂ ((r (y+y')).toMul : L) =
      algebraMap L ℂ ((r y).toMul : L) * algebraMap L ℂ ((r y').toMul : L) *
      sigmaMultiply S (log (p y)) (log (p y')) (log b) := by
  obtain ⟨z,t,γ,hz⟩ := lifts y
  obtain ⟨v,s,δ,hv⟩ := lifts y'
  obtain ⟨a,ha⟩ := period y z t γ hz
  obtain ⟨c,hc⟩ := period y' v s δ hv
  have hm : sigmaMultiply S z v (log b) = sigmaMultiply S (log (p y)) (log (p y')) (log b) := by
    have symm (x y w : ℂ) : sigmaMultiply S x y w = sigmaMultiply S y x w := by
      rw [sigmaMultiply,sigmaMultiply,add_comm x y,mul_comm]
    rw [ha,hc,h.mult_first,symm _ (_ + Λ c),h.mult_first,symm (log (p y'))]
  rw [← hm,sigmaMultiply,← mul_div_assoc]
  have ne : sigmaInverse S (z+v) (log b) ≠ 0 :=
    div_ne_zero (mul_ne_zero (h.nz _) (h.nz _)) (h.nz _)
  apply (eq_div_iff ne).mpr
  rw [chart _ _ _ _ (add _ _ _ _ _ _ _ _ hz hv), mul_mul_mul_comm,
    chart _ _ _ _ hz, chart _ _ _ _ hv, ← Complex.exp_add]
  congr 1
  ring

include h value lifts add period in
theorem lineCoeff_all
    (chart : ∀ y z t γ, lift y z t γ →
      algebraMap L ℂ ((r y).toMul : L) * sigmaInverse S z (log b) =
        Complex.exp (γ - t * log b)) (y y' : H) :
    r (y+y') = r y + r y' + E.μ (p y) (p y') b := by
  apply Additive.toMul.injective
  apply Units.ext
  apply (algebraMap L ℂ).injective
  change algebraMap L ℂ ((r (y+y')).toMul : L) =
    algebraMap L ℂ (((r y).toMul : L) * ((r y').toMul : L) * ((E.μ (p y) (p y') b).toMul : L))
  rw [map_mul,map_mul,value]
  exact lineChart h log b p r lift lifts add period chart y y'

include h period in
theorem liftChart
    (shift : ∀ y z t γ, lift y z t γ → ∀ a, lift y (z + Λ a) (t + quasi a) γ)
    (chart : ∀ y t γ, lift y (log (p y)) t γ →
      algebraMap L ℂ ((r y).toMul : L) * sigmaInverse S (log (p y)) (log b) =
        Complex.exp (γ - t * log b)) (y : H) (z t γ : ℂ) (hy : lift y z t γ) :
    algebraMap L ℂ ((r y).toMul : L) * sigmaInverse S z (log b) =
      Complex.exp (γ - t * log b) := by
  obtain ⟨a,rfl⟩ := period _ _ _ _ hy
  have hl := shift _ _ _ _ hy (-a)
  rw [map_neg,add_neg_cancel_right,map_neg] at hl
  rw [h.left, ← mul_assoc, chart _ _ _ hl, ← Complex.exp_add]
  congr 1
  ring

include h value lifts add period in
theorem lineCoeff
    (shift : ∀ y z t γ, lift y z t γ → ∀ a, lift y (z + Λ a) (t + quasi a) γ)
    (chart : ∀ y t γ, lift y (log (p y)) t γ →
      algebraMap L ℂ ((r y).toMul : L) * sigmaInverse S (log (p y)) (log b) =
        Complex.exp (γ - t * log b)) (y y' : H) :
    r (y+y') = r y + r y' + E.μ (p y) (p y') b :=
  E.lineCoeff_all h log value b p r lift lifts add period
    (liftChart h log b p r lift period shift chart) y y'

end SigmaExtension

end Q484.Height
