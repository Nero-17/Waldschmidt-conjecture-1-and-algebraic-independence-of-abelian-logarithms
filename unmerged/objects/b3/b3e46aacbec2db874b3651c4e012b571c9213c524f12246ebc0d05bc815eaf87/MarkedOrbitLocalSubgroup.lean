import Q484.HeightFull.LongFiniteIndex
namespace Q484.Height
open Q484.HeightDisk PowerSeries
open scoped Classical
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
theorem markedOrbitLocalSubgroup (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] (E : WeierstrassCurve K) [E.IsElliptic]
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1) :
    ∃ W T : PowerSeries K, LongWEquation E W ∧
      derivative (X*T) = PowerSeries.subst (X*T) (longField E W) ∧
      ∃ H : AddSubgroup E.toAffine.Point, ∃ e : parameterDisk p K ≃+ H,
      (∀ q : parameterDisk p K, (e q).val = longGroupPoint E W T q.val) ∧
      ∃ m : ℕ, 0 < m ∧ ∀ P : E.toAffine.Point, m • P ∈ H := by
  obtain ⟨W,T,hw,ht,H,e,he,hH⟩ := longGroupEquiv p E h1 h2 h3 h4 h6
  exact ⟨W,T,hw,ht,H,e,he,longUniformMultiple p E H hH⟩
#print axioms markedOrbitLocalSubgroup
end Q484.Height
