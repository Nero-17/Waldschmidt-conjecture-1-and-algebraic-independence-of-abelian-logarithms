import Q484.Main.Obstruction

namespace Q484.Refs25
open Q484.Geometry Q484.Main Q484.Spread Q484.Readout Q484.TangentBase

/- Q484, line 223. Bost, Algebraization, transcendence, and D-group
schemes, p. 30, §5.3.3, (5.17), extends the inclusion of the period
lattice into the Lie algebra. In bostPeriods the complex factor is on
the left. The analytic exponential is the one of §§4.2–4.3.
The comparison over the embedded algebraic closure suffices for each
given embedding of the number field. Main.chart_periods already handles
the choice of integral basis and tangent coordinates. -/
theorem periods_of_compatible_embedding
    (comparison : ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
      (Ω : Type) [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosure K Ω]
      [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
      (A : AbelianVariety K) (E : VectorExtension A),
      (baseChangeExtension Ω E).universal → bostPeriods E) :
    bostPeriodComparison := by
  intro K _ _ _ Ω _ _ _ _ A E hu
  let embedding : Ω →ₐ[K] ℂ := IsAlgClosed.lift
  letI : Algebra Ω ℂ := embedding.toRingHom.toAlgebra
  letI : IsScalarTower K Ω ℂ :=
    IsScalarTower.of_algebraMap_eq fun x => (embedding.commutes x).symm
  exact comparison K Ω A E hu

end Q484.Refs25
