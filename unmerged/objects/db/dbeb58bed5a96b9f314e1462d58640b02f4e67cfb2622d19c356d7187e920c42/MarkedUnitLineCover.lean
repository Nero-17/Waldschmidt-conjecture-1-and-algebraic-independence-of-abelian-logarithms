import Q484.HeightFull.SigmaLineComplex
open scoped NumberField
namespace Q484.Height

namespace SigmaExtension
variable {A C H L : Type} [AddCommGroup A] [AddCommGroup C] [AddCommGroup H]
    [Field L] [Algebra L ℂ] {S : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S Λ quasi) (log : A → ℂ) (b : A) (p : H →+ A)
    (lift : H → ℂ → ℂ → ℂ → Prop)
    (lifts : ∀ y, ∃ z t γ, lift y z t γ)
    (add : ∀ y z t γ y' z' t' γ', lift y z t γ → lift y' z' t' γ' →
      lift (y+y') (z+z') (t+t') (γ+γ'))
    (sub : ∀ y z t γ y' z' t' γ', lift y z t γ → lift y' z' t' γ' →
      lift (y-y') (z-z') (t-t') (γ-γ'))
    (kernel : ∀ z t γ, lift 0 z t γ → ∀ a, z = Λ a →
      Complex.exp (γ - t * log b) = Complex.exp (-(quasi a * log b)))

include h sub kernel in
theorem lineCover_independent (u : ℂ →+ C)
    (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
    {y : H} {z t γ v s δ : ℂ}
    (hz : lift y z t γ) (hv : lift y v s δ) (hu : u z = u v) :
    Complex.exp (γ - t*log b) / sigmaInverse S z (log b) =
      Complex.exp (δ - s*log b) / sigmaInverse S v (log b) := by
  have hd := sub _ _ _ _ _ _ _ _ hz hv
  rw [sub_self] at hd
  obtain ⟨a,ha⟩ := (exactness (z-v)).mp (by rw [map_sub,hu,sub_self])
  have he := kernel _ _ _ hd a ha.symm
  rw [show γ - t * log b = (δ - s * log b) + (γ - δ - (t-s) * log b) by ring,
    Complex.exp_add,he,show z = v + Λ a by rw [ha,add_sub_cancel],h.left,
    mul_div_mul_right _ _ (Complex.exp_ne_zero _)]

include h lifts add sub kernel in
theorem lineCover (u : ℂ →+ C) (ι : A →+ C)
    (law : ∀ a, u (log a) = ι a)
    (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
    (point : ∀ y z t γ, lift y z t γ → u z = ι (p y))
    (i : Additive Lˣ → H)
    (torus : ∀ m, lift (i m) 0 0 (Complex.log (algebraMap L ℂ (m.toMul : L)))) :
    ∃ rC : H → ℂ, (∀ y, rC y ≠ 0) ∧
      (∀ m, rC (i m) = algebraMap L ℂ (m.toMul : L)) ∧
      (∀ y z t γ, lift y z t γ →
        rC y * sigmaInverse S z (log b) = Complex.exp (γ - t * log b)) ∧
      ∀ y y', rC (y+y') = rC y * rC y' *
        sigmaMultiply S (log (p y)) (log (p y')) (log b) := by
  choose z t γ hz using lifts
  let rC (y : H) := Complex.exp (γ y - t y * log b) / sigmaInverse S (z y) (log b)
  have ne (v : ℂ) : sigmaInverse S v (log b) ≠ 0 :=
    div_ne_zero (mul_ne_zero (h.nz _) (h.nz _)) (h.nz _)
  have chart (y : H) (v s δ : ℂ) (hv : lift y v s δ) :
      rC y * sigmaInverse S v (log b) = Complex.exp (δ - s * log b) :=
    (eq_div_iff (ne v)).mp (lineCover_independent h log b lift sub kernel u exactness (hz y) hv ((point _ _ _ _ (hz y)).trans (point _ _ _ _ hv).symm))
  refine ⟨rC, fun y => div_ne_zero (Complex.exp_ne_zero _) (ne _), ?_, chart, ?_⟩
  · intro m
    have he := chart _ _ _ _ (torus m)
    rw [h.axis,mul_one,zero_mul,sub_zero,Complex.exp_log
      ((map_ne_zero (algebraMap L ℂ)).mpr m.toMul.ne_zero)] at he
    exact he
  intro y y'
  have hm : sigmaMultiply S (z y) (z y') (log b) =
      sigmaMultiply S (log (p y)) (log (p y')) (log b) :=
    h.mult_replace u exactness ((point _ _ _ _ (hz y)).trans (law _).symm)
      ((point _ _ _ _ (hz y')).trans (law _).symm) rfl
  rw [← hm,sigmaMultiply,← mul_div_assoc]
  apply (eq_div_iff (ne _)).mpr
  rw [chart _ _ _ _ (add _ _ _ _ _ _ _ _ (hz y) (hz y')),mul_mul_mul_comm,
    chart _ _ _ _ (hz y),chart _ _ _ _ (hz y'),← Complex.exp_add]
  congr 1
  ring

#print axioms lineCover
end SigmaExtension

end Q484.Height

