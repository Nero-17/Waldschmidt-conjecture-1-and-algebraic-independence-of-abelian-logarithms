import Q484.HeightFull.MarkedPsiCutIdeal
namespace Q484.HeightGrid
open Q484.Smooth Q484.Readout NumberField IsDedekindDomain
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]

theorem chosenPsiOrder (v : FinitePlace F) (Q U X Z X₀ Z₀ : Ideal (𝓞 F)) (D E J cut : ℕ)
    (hx : emultiplicity v.maximalIdeal.asIdeal X ≤ emultiplicity v.maximalIdeal.asIdeal X₀)
    (hz : emultiplicity v.maximalIdeal.asIdeal Z ≤ emultiplicity v.maximalIdeal.asIdeal Z₀)
    (n : ℕ)
    (hn : Q * X^D * (U * X^E)^J * factorialIdeal J * Z^cut ≤ v.maximalIdeal.asIdeal ^ n) :
    Q * X₀^D * (U * X₀^E)^J * factorialIdeal J * Z₀^cut ≤ v.maximalIdeal.asIdeal ^ n := by
  let p := v.maximalIdeal.asIdeal
  have hp : Prime p := by
    have h := v.maximalIdeal.isPrime
    refine ⟨v.maximalIdeal.ne_bot, fun hu => h.ne_top (Ideal.isUnit_iff.mp hu), ?_⟩
    intro I K
    simp_rw [Ideal.dvd_iff_le, IsConcreteLE.le_iff]
    contrapose!
    rintro ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩
    exact ⟨x * y, Ideal.mul_mem_mul hx hy, fun he => (h.mem_or_mem he).elim hx' hy'⟩
  have mul {a b c d : Ideal (𝓞 F)} (ha : emultiplicity p a ≤ emultiplicity p b)
      (hc : emultiplicity p c ≤ emultiplicity p d) :
      emultiplicity p (a*c) ≤ emultiplicity p (b*d) := by
    rw [emultiplicity_mul hp, emultiplicity_mul hp]
    exact add_le_add ha hc
  have pow {a b : Ideal (𝓞 F)} (ha : emultiplicity p a ≤ emultiplicity p b) (k : ℕ) :
      emultiplicity p (a^k) ≤ emultiplicity p (b^k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,pow_succ]; exact mul ih ha
  apply Ideal.dvd_iff_le.mp
  apply pow_dvd_iff_le_emultiplicity.mpr
  exact (pow_dvd_iff_le_emultiplicity.mp (Ideal.dvd_iff_le.mpr hn)).trans
    (mul (mul (mul (mul le_rfl (pow hx D)) (pow (mul le_rfl (pow hx E)) J)) le_rfl) (pow hz cut))

#print axioms chosenPsiOrder
end Q484.HeightGrid
