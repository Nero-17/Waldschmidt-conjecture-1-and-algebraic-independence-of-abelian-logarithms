import Q484.JointCrystal.Entry75Action
import Q484.JointCrystal.Entry75Window
import Q484.Katz.ModelTransport

namespace Q484.Katz
open Q484.Crystal Q484.JointCrystal Q484.Height Q484.Criterion Q484.Readout Module
set_option maxHeartbeats 1800000
variable {F K : Type} [Field F] [NormedField K] [CharZero F] [CharZero K]
    [Algebra F K]

/-- The target operator and the algebraic lift are indexed by the very same
crystalline action as the inverse comparison matrix in the window. -/
inductive Entry76Window (A : Matrix (Fin 2) (Fin 2) F)
    (T : Matrix (Fin 2) (Fin 2) K) : Prop where
  | mk {I : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
      [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
      {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
      {r : Basis (Fin 2) K M} {s : Basis (Fin 2) K N} {e : M ≃ₗ[K] N}
      {f : M →ₗ[K] M} {v : N →ₗ[K] N}
      (action : CurveAction r s e f v A) (target : T = LinearMap.toMatrix s s v)
      (a : ℤ) (ha : a ≠ 0) (l : I → Fin 2 → K) (g : PairIndex I → K)
      (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
      (m : MarkIndex I (PairIndex I) → ℂ) (hu : U.det ≠ 0) (hd : D.det = 1)
      (data : CurveFullWindowInput e₀ (scaledMarks (a : K) l g)
        (LinearMap.toMatrix r s e.toLinearMap)⁻¹ U (rawFrame U D m))

variable [IsUltrametricDist K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]

theorem Entry76Window.orbit {A : Matrix (Fin 2) (Fin 2) F}
    {T : Matrix (Fin 2) (Fin 2) K} (h : Entry76Window A T)
    (hd : ‖T.det‖ < 1) (ht : ‖T.trace‖ = 1) :
    KatzOrbit F T ∧ T.trace = algebraMap F K A.trace ∧ T.det = algebraMap F K A.det := by
  cases h with
  | mk action target a ha l g e₀ U D m hu hD data =>
    subst T
    obtain ⟨inter,hl,tr,det⟩ := action.spec
    have sep := matrix_ordinary_sep hd ht
    rw [tr,det] at sep
    have hs : (A.map (algebraMap F K)).trace ^ 2 ≠ 4 * (A.map (algebraMap F K)).det := by
      simpa only [Matrix.trace_fin_two,Matrix.det_fin_two,Matrix.map_apply,map_sub,map_add,map_mul] using sep
    exact ⟨(entry75Window a ha l g A _ _ hl inter hs e₀ U D m hu hD data).1,tr,det⟩

namespace ModelData
variable [DecidableEq K] (G : ModelData F K)

def entry76Windows : Prop := ∀ x y, G.family.admissible x y →
    Entry76Window (G.lift (shortModel x y)) (G.frobenius (shortModel x y))

theorem entry76_orbits (h : G.entry76Windows) :
    ∀ x y, G.family.admissible x y →
      KatzOrbit F (G.frobenius (shortModel x y)) ∧
      (G.frobenius (shortModel x y)).trace = algebraMap F K (G.lift (shortModel x y)).trace ∧
      (G.frobenius (shortModel x y)).det = algebraMap F K (G.lift (shortModel x y)).det := by
  intro x y ha
  have ho : G.ordinary (shortModel x y) := ha.2.2.2.1
  exact (h x y ha).orbit ho.2.2.1 ho.2.2.2

#print axioms entry76_orbits
end ModelData
end Q484.Katz
