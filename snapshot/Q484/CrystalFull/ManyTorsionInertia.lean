import Q484.Division.Inertia

namespace Q484.CrystalFull
open NumberField

theorem manyTorsionInertia {K L O k : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [CommRing O] [IsDomain O] [Field k]
    [Algebra (𝓞 L) O] [Algebra O L] [IsScalarTower (𝓞 L) O L] [IsFractionRing O L]
    (w : Ideal (𝓞 L)) [w.IsPrime] [IsLocalization.AtPrime O w]
    (σ : L ≃ₐ[K] L) (hσ : ∀ x : 𝓞 L, σ • x - x ∈ w)
    (r : O →+* k) (hr : ∀ x ∈ w, r (algebraMap (𝓞 L) O x) = 0)
    (a b : O) (hab : σ (algebraMap O L a) = algebraMap O L b) : r a = r b := by
  have fix (x : 𝓞 L) : r (algebraMap (𝓞 L) O (σ • x)) = r (algebraMap (𝓞 L) O x) := by
    have e := hr _ (hσ x)
    rw [map_sub,map_sub,sub_eq_zero] at e
    exact e
  obtain ⟨⟨x,d⟩,hx⟩ := IsLocalization.surj w.primeCompl a
  have hb : b * algebraMap (𝓞 L) O (σ • (d : 𝓞 L)) = algebraMap (𝓞 L) O (σ • x) := by
    apply IsFractionRing.injective O L
    have ha := congrArg (algebraMap O L) hx
    rw [map_mul,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply] at ha ⊢
    rw [← hab]
    change σ (algebraMap O L a) * σ (algebraMap (𝓞 L) L (d : 𝓞 L)) = σ (algebraMap (𝓞 L) L x)
    rw [← map_mul,ha]
  have he := congrArg r hb
  rw [map_mul,fix,fix,← hx,map_mul] at he
  exact mul_right_cancel₀ (((IsLocalization.map_units O d).map r).ne_zero) he.symm

#print axioms manyTorsionInertia
end Q484.CrystalFull
