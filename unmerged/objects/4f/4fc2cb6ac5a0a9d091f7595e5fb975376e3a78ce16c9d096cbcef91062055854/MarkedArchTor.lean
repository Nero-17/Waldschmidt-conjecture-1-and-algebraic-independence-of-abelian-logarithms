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

variable (S : ℂ → ℂ) {Λ quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S Λ quasi)
    (g : ℂ →ₗ[ℝ] ℂ) (hg : ∀ v, g (Λ v) = quasi v)

include h hg in
theorem markedArchTorNormalized (w z₀ c : ℂ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {A L C : Type} [AddCommGroup A] [AddCommGroup C] [Field L] [Algebra L ℂ]
      (E : SigmaExtension A L) (ι : A →+ C) (u : ℂ →+ C)
      (log : A → ℂ) (_law : ∀ a, u (log a) = ι a)
      (_realize : ∀ a b d, algebraMap L ℂ ((E.μ a b d).toMul : L) =
        sigmaMultiply S (log a) (log b) (log d))
      (_exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
      (b : A) (_hw : ι b = u w) (x₀ : E.Point b), ι x₀.base = u z₀ →
      algebraMap L ℂ (x₀.value.toMul : L) = c →
      ∀ (n r : ℕ), 0 < n → r ≤ n → ∀ (x : E.Point b) (z : ℂ),
      n • x = r • x₀ → ι x.base = u z →
      let a := algebraMap L ℂ (x.value.toMul : L) * sigmaInverse S z w * Complex.exp (g z * w)
      ‖a‖ ≤ M ∧ ‖a⁻¹‖ ≤ M := by
  obtain ⟨M,hM,hm⟩ := boundedRoot (c * sigmaInverse S z₀ w * Complex.exp (g z₀ * w))
  refine ⟨M,hM,?_⟩
  intro A L C _ _ _ _ E ι u log law realize exactness b hw x₀ hz₀ hc₀
  let V := E.coordinates ι u S log law realize h exactness
  let F (x : E.Point b) (z : ℂ) := V.value b x z w * Complex.exp (g z * w)
  have pow (n : ℕ) (x : E.Point b) (z : ℂ) (hz : ι x.base = u z) :
      F (n • x) (n • z) = F x z ^ n := by
    unfold F
    erw [PointBiextension.first_power V n b x z w hw hz,map_nsmul,smul_mul_assoc,
      Complex.exp_nsmul]
    rw [mul_pow]

  have shift (x : E.Point b) (z : ℂ) (v : ℤ × ℤ) : F x (z + Λ v) = F x z := by
    change algebraMap L ℂ (x.value.toMul : L) * sigmaInverse S (z+Λ v) w *
      Complex.exp (g (z+Λ v) * w) = algebraMap L ℂ (x.value.toMul : L) *
        sigmaInverse S z w * Complex.exp (g z * w)
    rw [h.left,map_add,hg,add_mul,← mul_assoc,mul_assoc,← Complex.exp_add]
    congr 2
    abel
  intro n r hn hr x z hx hz
  apply hm n r hn hr (F x z)
  rw [← hc₀]
  change F x z ^ n = F x₀ z₀ ^ r
  have he : n • x.base = r • x₀.base :=
    (map_nsmul (E.projection b) n x).symm.trans
      ((congrArg (E.projection b) hx).trans (map_nsmul (E.projection b) r x₀))
  obtain ⟨v,hv⟩ := (exactness (n • z - r • z₀)).mp (by
    rw [map_sub,map_nsmul,map_nsmul,← hz₀,← hz,← map_nsmul,he,map_nsmul,sub_self])
  rw [← pow n x z hz,← pow r x₀ _ hz₀,hx,
    show n • z = r • z₀ + Λ v by rw [hv]; abel,shift]

include h hg in
theorem markedArchTor (w z₀ c : ℂ) (hw' : S w ≠ 0) (K : Set ℂ) (hK : IsCompact K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (n r : ℕ), 0 < n → r ≤ n → ∀ a : ℂ, a ^ n = c ^ r →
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

include h hg in
theorem markedArchTorNormalized (w z₀ c : ℂ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {A L C : Type} [AddCommGroup A] [AddCommGroup C] [Field L] [Algebra L ℂ]
      (E : SigmaExtension A L) (ι : A →+ C) (u : ℂ →+ C)
      (log : A → ℂ) (_law : ∀ a, u (log a) = ι a)
      (_realize : ∀ a b d, algebraMap L ℂ ((E.μ a b d).toMul : L) =
        sigmaMultiply S (log a) (log b) (log d))
      (_exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
      (b : A) (_hw : ι b = u w) (x₀ : E.Point b), ι x₀.base = u z₀ →
      algebraMap L ℂ (x₀.value.toMul : L) = c →
      ∀ (n r : ℕ), 0 < n → r ≤ n → ∀ (x : E.Point b) (z : ℂ),
      n • x = r • x₀ → ι x.base = u z → z ∈ K → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∀ p ∈ {a | S a = 0}, ε ≤ ‖z-p‖) →
      (∀ p ∈ {a | S (a+w) = 0}, ε ≤ ‖z-p‖) →
      ‖algebraMap L ℂ (x.value.toMul : L)‖ ≤ B/ε ∧
      ‖(algebraMap L ℂ (x.value.toMul : L))⁻¹‖ ≤ B/ε := by
  obtain ⟨M,hM,hm⟩ := markedArchTorNormalized S h g hg w z₀ c
  obtain ⟨D,hD,hd⟩ := chart_sigma_quotients h K hK w 1
  have hc := (g.continuous_of_finiteDimensional.mul (continuous_const (y := w)))
  obtain ⟨P,hP⟩ := hK.exists_bound_of_continuousOn hc.cexp.continuousOn
  obtain ⟨Q,hQ⟩ := hK.exists_bound_of_continuousOn hc.neg.cexp.continuousOn
  let T := max 1 (max P Q)
  have ht : 1 ≤ T := le_max_left _ _
  refine ⟨max 1 (M*T*D), le_max_left _ _, ?_⟩
  intro A L C _ _ _ _ E ι u log law realize exactness b hw x₀ hz₀ hc₀ n r hn hr x z hx hz hk ε he he' h₀ h₁
  have hnz : S z ≠ 0 := fun e => by simpa using he.trans_le (h₀ z e)
  have hnp : S (z+w) ≠ 0 := fun e => by simpa using he.trans_le (h₁ z e)
  obtain ⟨_,hb,hi⟩ := hd z hk ε he he' h₀ h₁
  rw [one_mul] at hb hi
  let a := algebraMap L ℂ (x.value.toMul : L) * sigmaInverse S z w * Complex.exp (g z * w)
  have ha : ‖a‖ ≤ M ∧ ‖a⁻¹‖ ≤ M := hm E ι u log law realize exactness b hw x₀ hz₀ hc₀ n r hn hr x z hx hz
  have ep : ‖Complex.exp (g z * w)‖ ≤ T :=
    (hP z hk).trans ((le_max_left _ _).trans (le_max_right _ _))
  have eq : ‖(Complex.exp (g z * w))⁻¹‖ ≤ T := by
    rw [← Complex.exp_neg]
    exact (hQ z hk).trans ((le_max_right _ _).trans (le_max_right _ _))
  have e : algebraMap L ℂ (x.value.toMul : L) =
      a * (Complex.exp (g z * w))⁻¹ * (S (z+w) / (S z * S w)) := by
    unfold a sigmaInverse
    simp only [sigmaLead,if_neg hnz,if_neg hw',if_neg hnp]
    rw [mul_inv_cancel_right₀ (Complex.exp_ne_zero _)]
    field_simp
  have aux (u v t : ℂ) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ T) (ht' : ‖t‖ ≤ D/ε) :
      ‖u*v*t‖ ≤ max 1 (M*T*D)/ε := by
    rw [norm_mul,norm_mul]
    refine (mul_le_mul (mul_le_mul hu hv (norm_nonneg _) (zero_le_one.trans hM))
      ht' (norm_nonneg _) (by positivity)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_max_right _ _) he.le
  rw [e,mul_inv,mul_inv,inv_inv]
  exact ⟨aux _ _ _ ha.1 eq hb,aux _ _ _ ha.2 ep hi⟩
#print axioms markedArchTorNormalized
#print axioms markedArchTor
end Q484.Height.SigmaExtension
