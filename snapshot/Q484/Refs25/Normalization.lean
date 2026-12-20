import Q484.Division.Normalization

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

namespace Q484.Refs25
open Q484.Geometry Q484.Readout Q484.Division

/-- Milne, Abelian Varieties, Corollary 20.8, pp. 147–148, on the open
where n is invertible. The normalization is étale at each prime above
that open. No finite presentation of the upper stalk is required. -/
theorem normalization_iff_etaleAt
    {K : Type} [Field K] [NumberField K]
    (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [IsGalois K Ω]
    (A : AbelianVariety K) :
    milneNormalization Ω A ↔
    ∀ (U : (Spec (.of (𝓞 K))).Opens), GoodModel A U →
    ∀ P : A.points, ∀ n : ℕ, 0 < n →
    ∀ D : IntermediateField K Ω, ∀ [NumberField D],
      D = IntermediateField.adjoin K
        (fiberCoordinates A.variety n (A.extend Ω P)) →
      ∀ (v : Ideal (𝓞 K)) [hv : v.IsMaximal],
        (⟨v, inferInstance⟩ : PrimeSpectrum (𝓞 K)) ∈ basePrimes U → (n : 𝓞 K) ∉ v →
        ∀ (w : Ideal (𝓞 D)) [w.IsMaximal] [w.LiesOver v],
          Algebra.IsEtaleAt (𝓞 K) w := by
  constructor
  · intro h U M P n hn D hD he v hv hu hi w hw hl
    let := Localization.AtPrime.algebraOfLiesOver v w
    have : Algebra.FormallyEtale (Localization.AtPrime v) (Localization.AtPrime w) :=
      h U M P n hn D he v hu hi w
    exact Algebra.FormallyEtale.comp (𝓞 K) (Localization.AtPrime v) (Localization.AtPrime w)
  · intro h U M P n hn D hD he v hv hu hi w hw hl
    let := Localization.AtPrime.algebraOfLiesOver v w
    have : Algebra.IsEtaleAt (𝓞 K) w := h U M P n hn D he v hu hi w
    exact Algebra.FormallyEtale.localization_base v.primeCompl

end Q484.Refs25
