import Q484.HeightFull.SigmaCocycle

namespace Q484.Height
noncomputable section

structure SigmaExtension (A L : Type) [AddCommGroup A] [Field L] where
  μ : A → A → A → Additive Lˣ
  zero : ∀ a b, μ 0 a b = 0
  axis : ∀ a b, μ a b 0 = 0
  symm : ∀ a b c, μ a b c = μ b a c
  assoc : ∀ a b c t, μ a b t + μ (a+b) c t = μ b c t + μ a (b+c) t
  square : ∀ a b x y, μ x y a + μ x y b + μ a b (x+y) =
    μ a b x + μ a b y + μ x y (a+b)

namespace SigmaExtension
variable {A C : Type} [AddCommGroup A] [AddCommGroup C]
  (L : Type) [Field L] [Algebra L ℂ] (S : ℂ → ℂ) {Λ quasi : ℤ × ℤ →+ ℂ}
  (h : SigmaPeriods S Λ quasi) (ι : A →+ C) (u : ℂ →+ C)
  (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z) (log : A → ℂ)
  (law : ∀ a, u (log a) = ι a)
  (rat : ∀ a b c, ∃ x : L, algebraMap L ℂ x = sigmaMultiply S (log a) (log b) (log c))

set_option maxHeartbeats 1400000 in
def from_periods :
    {E : SigmaExtension A L // ∀ a b c, algebraMap L ℂ ((E.μ a b c).toMul : L) =
      sigmaMultiply S (log a) (log b) (log c)} := by
  have nz (x y : ℂ) : sigmaInverse S x y ≠ 0 :=
    div_ne_zero (mul_ne_zero (h.nz _) (h.nz _)) (h.nz _)
  choose r hr using rat
  have nr (a b c) : r a b c ≠ 0 := by
    intro he
    have hm := hr a b c
    rw [he, map_zero] at hm
    exact div_ne_zero (mul_ne_zero (nz _ _) (nz _ _)) (nz _ _) hm.symm
  let μ := fun a b c => Additive.ofMul (Units.mk0 (r a b c) (nr a b c))
  let g : Additive Lˣ → ℂ := fun m => algebraMap L ℂ (m.toMul : L)
  have hg : Function.Injective g := fun _ _ he =>
    Additive.toMul.injective (Units.ext ((algebraMap L ℂ).injective he))
  have ga (m n) : g (m+n) = g m * g n := map_mul (algebraMap L ℂ) _ _
  have gz : g 0 = 1 := map_one _
  have gm (a b c) : g (μ a b c) = sigmaMultiply S (log a) (log b) (log c) := hr a b c
  have hz : u (log 0) = u 0 := by rw [law, map_zero, map_zero]
  have ha (x y) : u (log (x+y)) = u (log x + log y) := by rw [law, map_add, map_add, law, law]
  have sy (x y) : sigmaInverse S x y = sigmaInverse S y x := by
    rw [sigmaInverse, sigmaInverse, add_comm x y, mul_comm]
  refine ⟨⟨μ, ?_, ?_, ?_, ?_, ?_⟩, hr⟩
  · intro a b
    apply hg
    rw [gm, gz, h.mult_replace u exactness hz rfl rfl, sigmaMultiply, zero_add, h.axis,
      one_mul, div_self (nz _ _)]
  · intro a b
    apply hg
    rw [gm, gz, h.mult_replace u exactness rfl rfl hz, sigmaMultiply,
      sy _ 0, sy (log b) 0, sy (_+_) 0, h.axis, h.axis, h.axis, one_mul, div_one]
  · intro a b c
    apply hg
    rw [gm, gm, sigmaMultiply, sigmaMultiply, add_comm, mul_comm]
  · intro a b c t
    apply hg
    simp only [ga, gm]
    rw [h.mult_replace u exactness (ha a b) rfl rfl,
      h.mult_replace u exactness rfl (ha b c) rfl, h.mult_assoc]
  · intro a b x y
    apply hg
    simp only [ga, gm]
    rw [h.mult_replace u exactness rfl rfl (ha x y),
      h.mult_replace u exactness rfl rfl (ha a b)]
    unfold sigmaMultiply
    rw [sy (log a) (log x + log y), sy (log b) (log x + log y),
      sy (log a + log b) (log x + log y), sy (log a) (log x), sy (log b) (log x),
      sy (log a) (log y), sy (log b) (log y), sy (log a + log b) (log x),
      sy (log a + log b) (log y)]
    field_simp [nz]

def of_periods : SigmaExtension A L := (from_periods L S h ι u exactness log law rat).val

theorem of_periods_value (a b c : A) :
    algebraMap L ℂ (((of_periods L S h ι u exactness log law rat).μ a b c).toMul : L) =
      sigmaMultiply S (log a) (log b) (log c) :=
  (from_periods L S h ι u exactness log law rat).property a b c

end SigmaExtension
end
end Q484.Height
