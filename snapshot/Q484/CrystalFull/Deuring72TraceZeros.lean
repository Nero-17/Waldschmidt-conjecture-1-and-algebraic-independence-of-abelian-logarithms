import Q484.Crystal.TraceFormulaExists
import Q484.Crystal.GenericPair
import Q484.CrystalFull.Deuring72TraceFraction
import Q484.CrystalFull.Deuring72InfiniteTorsion

namespace Q484.Crystal
open Filter MvPolynomial WeierstrassCurve.Affine
universe u

theorem deuring72_zeros {L T : Type*} [Field L] [DecidableEq L] [IsAlgClosed L]
    [Infinite L] {V : WeierstrassCurve.Affine L} [V.IsElliptic]
    [DecidableEq V.FunctionField] (A : TraceAtlas V) [Infinite T]
    (r : T → V.Point) (inj : Function.Injective r) (aff : ∀ t, r t ∈ affineOpen V)
    (P : MvPolynomial Bool L) :
    aeval (traceFormulaCoords V) P = 0 ↔ ∀ t, eval (affineCoords V (r t)) P = 0 := by
  constructor
  · intro h t
    refine affine_generic_zero V P ?_ (r t) (aff t)
    filter_upwards [trace_polynomial_formula A P] with z hz
    rw [← hz, h, map_zero]
    simp
  · intro h
    by_contra hn
    obtain ⟨t,ht⟩ := (inj.tendsto_cofinite.eventually (trace_formula_nonzero A P hn)).exists
    exact ht (h t)

theorem deuring72_infinite_samples {K : Type u} [Field K] [DecidableEq K]
    [IsAlgClosed K] [CharZero K] (count : TraceTorsionCount.{u} 0)
    (E : WeierstrassCurve K) [E.IsElliptic]
    (good : E.toAffine.Point → Prop) (hg : ∀ᶠ z in cofinite, good z) :
    Set.Infinite {z : E.toAffine.Point | (∃ n : ℕ, 0 < n ∧ n • z = 0) ∧
      z ∈ affineOpen E.toAffine ∧ good z} := by
  intro fin
  have avoid := fin.eventually_cofinite_notMem
  have ha : ∀ᶠ z in cofinite, z ∈ affineOpen E.toAffine := affineOpen_finite E.toAffine
  apply deuring72_infinite_torsion count E
  have he : ∀ᶠ z : E.toAffine.Point in cofinite, ¬ (∃ n : ℕ, 0 < n ∧ n • z = 0) := by
    filter_upwards [hg,ha,avoid] with z hz ho hn
    exact fun h => hn ⟨h,ho,hz⟩
  have hf : {z : E.toAffine.Point | ¬ ¬ (∃ n : ℕ, 0 < n ∧ n • z = 0)}.Finite := he
  simpa only [not_not] using hf

end Q484.Crystal
