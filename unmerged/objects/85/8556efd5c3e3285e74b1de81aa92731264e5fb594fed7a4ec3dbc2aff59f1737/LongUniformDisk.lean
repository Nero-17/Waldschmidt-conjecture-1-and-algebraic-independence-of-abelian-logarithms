import Q484.HeightFull.LongFiniteIndex
namespace Q484.Height
open Q484.HeightDisk PowerSeries
open scoped Classical
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
theorem longUniformDisk (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] (E : WeierstrassCurve K) [E.IsElliptic]
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1) :
    ∃ W T : PowerSeries K, LongWEquation E W ∧
      derivative (X*T) = PowerSeries.subst (X*T) (longField E W) ∧
      ∃ m : ℕ, 0 < m ∧ ∃ log : E.toAffine.Point →+ parameterDisk p K,
        ∀ P, longGroupPoint E W T (log P).val = m • P := by
  obtain ⟨W,T,hw,ht,H,e,he,hH⟩ := longGroupEquiv p E h1 h2 h3 h4 h6
  obtain ⟨m,hm,mem⟩ := longUniformMultiple p E H hH
  let f : E.toAffine.Point →+ H := {
    toFun := fun P => ⟨m • P,mem P⟩
    map_zero' := Subtype.ext (smul_zero m)
    map_add' := fun P Q => Subtype.ext (smul_add m P Q) }
  refine ⟨W,T,hw,ht,m,hm,e.symm.toAddMonoidHom.comp f,fun P => ?_⟩
  change longGroupPoint E W T (e.symm (f P)).val = (f P).val
  rw [← he,e.apply_symm_apply]
#print axioms longUniformDisk
end Q484.Height
