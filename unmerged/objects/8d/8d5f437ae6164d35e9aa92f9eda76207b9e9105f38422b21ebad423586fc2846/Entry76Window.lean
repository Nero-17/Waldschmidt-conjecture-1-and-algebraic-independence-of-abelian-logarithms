import Q484.JointCrystal.Entry75Action
import Q484.JointCrystal.Entry75RowAction
import Q484.JointCrystal.Entry75RowPhysical
import Q484.SingleCrystal.OrbitWindow
import Q484.SingleCrystal.CurvePhysicalInput
import Q484.Katz.ModelTransport
open NumberField

namespace Q484.Katz
open Q484.Crystal Q484.JointCrystal Q484.Height Q484.Criterion Q484.Readout Module
set_option maxHeartbeats 1800000
variable {F K : Type} [Field F] [NormedField K] [CharZero F] [CharZero K]
    [Algebra F K]

/-- The target operator and the algebraic lift are indexed by the very same
crystalline action as the transposed comparison matrix in the window. -/
inductive Entry76Window (A : Matrix (Fin 2) (Fin 2) F)
    (T : Matrix (Fin 2) (Fin 2) K) : Prop where
  | mkStation {I : Type} [LinearOrder I] [Fintype I] [Finite (PairIndex I)]
      [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
      {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
      {r : Basis (Fin 2) K M} {s : Basis (Fin 2) K N} {e : M ≃ₗ[K] N}
      {f : M →ₗ[K] M} {v : N →ₗ[K] N}
      (action : CurveAction r s e f v A.transpose) (target : T = LinearMap.toMatrix s s v)
      (a : ℤ) (ha : a ≠ 0) (l : I → Fin 2 → K) (g : PairIndex I → K)
      {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
      (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
      (m : MarkIndex I (PairIndex I) → ℂ) (hu : U.det ≠ 0) (hd : D.det = 1)
      (data : CurveStationWindow e₀ (scaledMarks (a : K) l g)
        (LinearMap.toMatrix r s e.toLinearMap).transpose U (rawFrame U D m))

theorem Entry76Window.mk {A : Matrix (Fin 2) (Fin 2) F}
    {T : Matrix (Fin 2) (Fin 2) K} {I : Type} [LinearOrder I] [Fintype I] [Finite (PairIndex I)]
      [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
      {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
      {r : Basis (Fin 2) K M} {s : Basis (Fin 2) K N} {e : M ≃ₗ[K] N}
      {f : M →ₗ[K] M} {v : N →ₗ[K] N}
      (action : CurveAction r s e f v A.transpose) (target : T = LinearMap.toMatrix s s v)
      (a : ℤ) (ha : a ≠ 0) (l : I → Fin 2 → K) (g : PairIndex I → K)
      {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
      {Base : Type} [Field Base] [NumberField Base]
      (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
      [place.LiesOver (Ideal.span {(prime : ℤ)})]
      (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
      (m : MarkIndex I (PairIndex I) → ℂ) (hu : U.det ≠ 0) (hd : D.det = 1)
      (data : CurvePhysicalInput prime place e₀ (scaledMarks (a : K) l g)
        (LinearMap.toMatrix r s e.toLinearMap).transpose U D m) :
    Entry76Window A T :=
  .mkStation action target a ha l g planes e₀ U D m hu hd
    (CurvePhysicalInput.chosen prime place hu (by rw [hd]; exact one_ne_zero) data).window.station

variable [IsUltrametricDist K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]

theorem Entry76Window.rowOrbit {A : Matrix (Fin 2) (Fin 2) F}
    {T : Matrix (Fin 2) (Fin 2) K} (h : Entry76Window A T)
    (hd : ‖T.det‖ < 1) (ht : ‖T.trace‖ = 1) :
    KatzOrbit F T.transpose ∧ T.trace = algebraMap F K A.trace ∧ T.det = algebraMap F K A.det := by
  cases h with
  | mkStation action target a ha l g planes e₀ U D m hu hD data =>
    subst T
    obtain ⟨inter,hl,tr,det⟩ := action.spec
    rw [Matrix.trace_transpose] at tr
    rw [Matrix.det_transpose] at det
    have sep := matrix_ordinary_sep hd ht
    rw [tr,det] at sep
    have hs : (A.map (algebraMap F K)).trace ^ 2 ≠ 4 * (A.map (algebraMap F K)).det := by
      simpa only [Matrix.trace_fin_two,Matrix.det_fin_two,Matrix.map_apply,map_sub,map_add,map_mul] using sep
    obtain ⟨conj,hb⟩ := entry75RowAction action _ rfl
    refine ⟨?_,tr,det⟩
    have phys := CurveTestWindow.physical e₀ _ _ U (U * D) _ (by rw [Matrix.det_mul,hD,mul_one])
      hu (curve_rawFrame_pure U D m)
      (data.orbit.toTests planes)
    have tests := originalMarks_tests a ha l g _ (integerTests_by_degree _ _ U hb hu phys)
    refine orbit_of_double_frame A (originalMarks l g) _ _ hb conj hs ?_
    intro p hp n z
    exact (kernel_iff hb tests p).mp hp n _ (fiveShears_det z)

#print axioms Entry76Window.mk
#print axioms Entry76Window.rowOrbit
end Q484.Katz
