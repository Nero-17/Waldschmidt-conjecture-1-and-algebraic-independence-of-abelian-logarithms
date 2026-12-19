import Q484.SignedFull.DirectPsiRawBase
import Q484.SignedFull.DirectPsiRawIdealRows
import Q484.Smooth.Principal

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Local Q484.Smooth Q484.Mixed NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 1600000

theorem rank61SingleBasePrices {I Base : Type} [Fintype I] [Field Base] [NumberField Base]
    (g₂ : Base) (t : I → Base) (q : ℕ) [Fact q.Prime]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(q : ℤ)})] :
    ∃ B Z₀ : ℝ, 1 ≤ B ∧ 0 ≤ Z₀ ∧
    ∀ {F : Type} [Field F] [NumberField F] [Algebra Base F] (j : Base →+* F),
    ∃ Z : Ideal (𝓞 F), Z ≠ ⊥ ∧ IdealClears Z (2:F)⁻¹ ∧ IdealClears Z (j g₂/2) ∧
      (∀ i, IdealClears Z (j (t i))) ∧
      (∀ v : ↥(receivingPlaces F place),
        let σ := algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
        ‖σ (2:F)⁻¹‖ ≤ B ∧ ‖σ (j g₂/2)‖ ≤ B ∧ ∀ i, ‖σ (j (t i))‖ ≤ B) ∧
      (∀ v : InfinitePlace F, ‖v.embedding (j g₂/2)‖ ≤ B ∧ ∀ i, ‖v.embedding (j (t i))‖ ≤ B) ∧
      normalizedLogNorm (Z^2) ≤ Z₀ := by
  obtain ⟨z,hz,B,hB,base⟩ := rawPsiBase (fun _ : PsiAxis I => g₂) t q
  have hz₂ : 1 ≤ ((z^2 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ z^2 from Nat.succ_le_of_lt (pow_pos hz 2))
  refine ⟨B,Real.log ((z^2 : ℕ) : ℝ),hB,Real.log_nonneg hz₂,?_⟩
  intro F _ _ _ j
  obtain ⟨⟨h2,hg,ht⟩,arch,recv⟩ := base j
  let a : PsiAxis I := .inr (.inl 0)
  refine ⟨Ideal.span {(z : 𝓞 F)},natCast_span_ne_bot hz,h2,hg a,ht,?_,?_,?_⟩
  · intro v
    obtain ⟨h₂,hg',ht'⟩ := recv (algebraMap F (receiveField F q place ((receivingIndex F place).symm v)))
    exact ⟨h₂,hg' a,ht'⟩
  · intro v
    exact ⟨(arch v.embedding).2.1 a,(arch v.embedding).2.2⟩
  · rw [Ideal.span_singleton_pow, ← Nat.cast_pow, normalizedLogNorm_natCast]

#print axioms rank61SingleBasePrices
end Q484.Signed.Direct
