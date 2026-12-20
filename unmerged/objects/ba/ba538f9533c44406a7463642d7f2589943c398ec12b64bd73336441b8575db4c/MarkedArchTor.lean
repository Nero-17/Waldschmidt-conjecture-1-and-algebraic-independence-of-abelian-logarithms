import Q484.HeightFull.SigmaExtensionFrame
import Q484.HeightComplex.ChartSigma
namespace Q484.Height.SigmaExtension
open Q484.HeightComplex
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency true

private theorem boundedRoot (c : ℂ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (n r : ℕ), 0 < n → r ≤ n → ∀ a : ℂ, a ^ n = c ^ r →
      ‖a‖ ≤ M ∧ ‖a⁻¹‖ ≤ M := by
  let M := max 1 (max ‖c‖ ‖c⁻¹‖)
  have h : 1 ≤ M := le_max_left _ _
  refine ⟨M,h,?_⟩
  intro n r hn hr a ha
  have aux (u v : ℂ) (e : u^n = v^r) (hv : ‖v‖ ≤ M) : ‖u‖ ≤ M := by
    by_contra! hu
    have ht := pow_lt_pow_left₀ hu (zero_le_one.trans h) hn.ne'
    rw [← norm_pow,e,norm_pow] at ht
    exact ht.not_ge ((pow_le_pow_left₀ (norm_nonneg _) hv r).trans (pow_le_pow_right₀ h hr))
  exact ⟨aux a c ha ((le_max_left _ _).trans (le_max_right _ _)),
    aux a⁻¹ c⁻¹ (by rw [inv_pow,ha,inv_pow]) ((le_max_right _ _).trans (le_max_right _ _))⟩

variable {A L C : Type} [AddCommGroup A] [AddCommGroup C] [Field L] [Algebra L ℂ]
    (E : SigmaExtension A L) (ι : A →+ C) (u : ℂ →+ C) (S : ℂ → ℂ)
    (log : A → ℂ) (law : ∀ a, u (log a) = ι a)
    (realize : ∀ a b c, algebraMap L ℂ ((E.μ a b c).toMul : L) =
      sigmaMultiply S (log a) (log b) (log c))
    {Λ quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S Λ quasi) (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
    (g : ℂ →ₗ[ℝ] ℂ) (hg : ∀ v, g (Λ v) = quasi v)

include law realize h exactness hg in
theorem markedArchTorNormalized (b : A) (w : ℂ) (hw : ι b = u w) (x₀ : E.Point b) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (n r : ℕ), 0 < n → r ≤ n → ∀ (x : E.Point b) (z : ℂ),
      n • x = r • x₀ → ι x.base = u z →
      let a := algebraMap L ℂ (x.value.toMul : L) * sigmaInverse S z w * Complex.exp (g z * w)
      ‖a‖ ≤ M ∧ ‖a⁻¹‖ ≤ M := by
  let V := E.coordinates ι u S log law realize h exactness
  let F (x : E.Point b) (z : ℂ) := V.value b x z w * Complex.exp (g z * w)
  have pow (n : ℕ) (x : E.Point b) (z : ℂ) (hz : ι x.base = u z) :
      F (n • x) (n • z) = F x z ^ n := by
    unfold F
    erw [PointBiextension.first_power V n b x z w hw hz,map_nsmul,smul_mul_assoc,
      Complex.exp_nsmul]
    rw [mul_pow]
    <;> rfl
  have shift (x : E.Point b) (z : ℂ) (v : ℤ × ℤ) : F x (z + Λ v) = F x z := by
    change algebraMap L ℂ (x.value.toMul : L) * sigmaInverse S (z+Λ v) w *
      Complex.exp (g (z+Λ v) * w) = algebraMap L ℂ (x.value.toMul : L) *
        sigmaInverse S z w * Complex.exp (g z * w)
    rw [h.left,map_add,hg,add_mul,← mul_assoc,mul_assoc,← Complex.exp_add]
    congr 2
    abel
  obtain ⟨M,hM,hm⟩ := boundedRoot (F x₀ (log x₀.base))
  refine ⟨M,hM,?_⟩
  intro n r hn hr x z hx hz
  apply hm n r hn hr (F x z)
  have he : n • x.base = r • x₀.base :=
    (map_nsmul (E.projection b) n x).symm.trans
      ((congrArg (E.projection b) hx).trans (map_nsmul (E.projection b) r x₀))
  obtain ⟨v,hv⟩ := (exactness (n • z - r • log x₀.base)).mp (by
    rw [map_sub,map_nsmul,map_nsmul,law,← hz,← map_nsmul,he,map_nsmul,sub_self])
  rw [← pow n x z hz,← pow r x₀ _ (law _).symm,hx,
    show n • z = r • log x₀.base + Λ v by rw [hv]; abel,shift]

#print axioms markedArchTorNormalized
end Q484.Height.SigmaExtension


