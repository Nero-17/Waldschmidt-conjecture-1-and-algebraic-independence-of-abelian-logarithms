import Q484.Height.PeriodQuotient
namespace Q484.Height
variable {B H : Type} [AddCommGroup B] [AddCommGroup H] {N : ℕ} [NeZero N]
local notation "A" => (ZMod N × ZMod N)

theorem markedArchPermBase (β : killedBy N B ≃+ A)
    (u : ℂ →+ H) (emb : B →+ H) (hemb : Function.Injective emb)
    (Λ : ℤ × ℤ →+ ℂ) (onto : Function.Surjective u) (hinj : Function.Injective Λ)
    (exactness : ∀ w, u w = 0 ↔ ∃ a, Λ a = w) (ω₁ ω₂ : ℂ)
    (period_eq : ∀ k, Λ k = k.1 * ω₁ + k.2 * ω₂) :
    ∃ p : Equiv.Perm A, ∀ t : A, let z := p t
      u (((z.1.val:ℝ)/N) • ω₁ + ((z.2.val:ℝ)/N) • ω₂) = emb (β.symm t).val := by
  let b := periodBasis u Λ onto hinj exactness N (NeZero.ne N)
  let f : A → killedBy N H := fun t => ⟨emb (β.symm t).val, by
    change N • emb (β.symm t).val = 0
    rw [← map_nsmul,show N • (β.symm t).val = 0 from (β.symm t).property,map_zero]⟩
  have hi : Function.Injective (fun t => b (f t)) :=
    fun _ _ h => β.symm.injective (Subtype.ext (hemb (congrArg Subtype.val (b.injective h))))
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi),fun t => ?_⟩
  let z := b (f t)
  let k : ℤ × ℤ := (z.1.val,z.2.val)
  have he : periodProjection u Λ exactness N (NeZero.ne N) k = f t := by
    apply b.injective
    change periodBasis u Λ onto hinj exactness N _ _ = z
    rw [periodBasis,bettiBasis_apply]
    simp [k]
  change u (((z.1.val:ℝ)/N) • ω₁ + ((z.2.val:ℝ)/N) • ω₂) = (f t).val
  refine Eq.trans ?_ (congrArg Subtype.val he)
  change _ = u ((N:ℚ)⁻¹ • Λ k)
  apply congrArg u
  rw [period_eq]
  simp only [k,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_natCast,
    Rat.smul_def,Rat.cast_inv,Rat.cast_natCast,Int.cast_natCast]
  ring

#print axioms markedArchPermBase
end Q484.Height
