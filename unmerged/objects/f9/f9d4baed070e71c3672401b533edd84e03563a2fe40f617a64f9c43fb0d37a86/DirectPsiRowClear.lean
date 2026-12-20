import Q484.SignedFull.DirectPsiRowIntegral
import Q484.Smooth.Principal

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Division Q484.Local Q484.Mixed NumberField IsDedekindDomain Q484.Upper Q484.Smooth
open scoped NumberField
variable {Base : Type} [Field Base] [NumberField Base]
    (F : Type) [Field F] [NumberField F]
    {V S T I : Type}

theorem psiRowDenLog (bits cut : ℕ) :
    normalizedLogNorm (Ideal.span {((2:𝓞 F)^bits)} *
      Ideal.span {((24^cut*(2*cut).factorial^3:ℕ):𝓞 F)}) =
    Real.log ((2^bits*(24^cut*(2*cut).factorial^3):ℕ):ℝ) := by
  rw [Ideal.span_singleton_mul_span_singleton,← normalizedLogNorm_natCast (K:=F)]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem psiRowIdeal {Q : Ideal (𝓞 F)} (cut : ℕ) (terms : S → ℕ → Finset T)
    (P : S → ℕ → T → MvPolynomial V F)
    (hc : ∀ u n, n ≤ cut → ∀ t, gridIdealClear Q (P u n t)) :
    ∀ u n, n ≤ cut → ∀ t ∈ terms u n, ∀ m, IdealClears Q ((P u n t).coeff m) :=
  fun u n hn t _ m => hc u n hn t m

variable [Algebra Base F] (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]

theorem psiRowClear (bits cut N : ℕ) [NeZero N] (terms : S → ℕ → Finset T)
    (P : S → ℕ → T → MvPolynomial V F) (z : I → F) (R₀ : ℝ)
    (hc : ∀ u n, n ≤ cut → ∀ t, gridIdealClear (Ideal.span {((2:𝓞 F)^bits)} *
      Ideal.span {((24^cut*(2*cut).factorial^3:ℕ):𝓞 F)}) (P u n t))
    (hz : ∀ v : ↥(receivingPlaces F place), ∀ i,
      ‖algebraMap F (receiveField F q place ((receivingIndex F place).symm v)) (z i)‖ ≤ R₀) :
    let H₁ := normalizedLogNorm (Ideal.span {((2:𝓞 F)^bits)} *
      Ideal.span {((24^cut*(2*cut).factorial^3:ℕ):𝓞 F)})
    ∀ v : ↥(receivingPlaces F place),
      let σ := algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
      (∀ u n, n ≤ cut → ∀ t ∈ terms u n, ∀ m, ‖σ ((P u n t).coeff m)‖ ≤ Real.exp H₁) ∧
      (‖σ ((12*N^4:ℕ):F)‖⁻¹ ≤ Real.exp (Real.log ((12*N^4:ℕ):ℝ))) ∧ (∀ i, ‖σ (z i)‖ ≤ R₀) := by
  rw [psiRowDenLog F bits cut]
  intro H₁ v σ
  exact ⟨fun u n hn t _ m => psiRowIntegral F q place v bits cut (P u n t) (hc u n hn t) m,
    psiRowTorsion F q place v N, hz v⟩

#print axioms psiRowDenLog
#print axioms psiRowIdeal
#print axioms psiRowClear
end Q484.Signed.Direct
