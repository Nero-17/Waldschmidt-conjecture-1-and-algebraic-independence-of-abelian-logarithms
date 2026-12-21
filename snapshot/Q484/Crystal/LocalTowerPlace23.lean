import Q484.Crystal.LocalPlaceLift23

namespace Q484.Crystal
open NumberField Q484.Division

theorem localTowerPlace23 {F E L K : Type} [Field F] [NumberField F]
    [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    [NormedField K] [IsUltrametricDist K]
    (σ : F →+* K) (τ : E →+* K) (h : ∀ x, τ (algebraMap F E x) = σ x)
    (v : Ideal (𝓞 L)) [v.LiesOver (markedPlace τ)] :
    v.LiesOver (markedPlace σ) := by
  letI : (markedPlace τ).LiesOver (markedPlace σ) := by
    rw [Ideal.liesOver_iff, Ideal.under_def]
    exact localPlaceLift23 σ τ h
  exact Ideal.LiesOver.trans v (markedPlace τ) (markedPlace σ)

#print axioms localTowerPlace23
end Q484.Crystal
