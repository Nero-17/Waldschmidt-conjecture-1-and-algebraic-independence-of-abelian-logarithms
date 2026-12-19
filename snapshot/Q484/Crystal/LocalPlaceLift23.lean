import Q484.Division.MarkedAbove

namespace Q484.Crystal
open NumberField Q484.Division

theorem localPlaceLift23 {F E K : Type} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [NormedField K] [IsUltrametricDist K]
    (σ : F →+* K) (τ : E →+* K) (h : ∀ x, τ (algebraMap F E x) = σ x) :
    markedPlace σ = Ideal.comap (algebraMap (𝓞 F) (𝓞 E)) (markedPlace τ) := by
  have above := markedPlace_above σ τ h
  rw [Ideal.liesOver_iff, Ideal.under_def] at above
  exact above

theorem localPlaceLiftComp23 {F E K : Type} [Field F] [NumberField F]
    [Field E] [NumberField E] [NormedField K] [IsUltrametricDist K]
    (σ : F →+* K) (τ : E →+* K) (f : F →+* E) (h : σ = τ.comp f) :
    letI : Algebra F E := f.toAlgebra
    markedPlace σ = Ideal.comap (algebraMap (𝓞 F) (𝓞 E)) (markedPlace τ) := by
  letI : Algebra F E := f.toAlgebra
  subst σ
  exact localPlaceLift23 (τ.comp f) τ (fun _ => rfl)

end Q484.Crystal
