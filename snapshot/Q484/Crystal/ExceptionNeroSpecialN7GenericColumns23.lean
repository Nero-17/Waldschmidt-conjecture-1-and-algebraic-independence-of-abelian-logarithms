import Q484.Crystal.ExceptionNeroFirstVeluClassDerivation

namespace Q484.Crystal.NeroFirstCopy
open Q484.Curve Q484.Signed

theorem specialN7GenericColumns23 {k F : Type} [Field k] [CharZero k] [Field F]
    (E : WeierstrassCurve k) [CharZero E.toAffine.FunctionField]
    (A B : k) (τ : F →+* k) (α S : F) (ha : α ≠ 0)
    {H : Type*} [Fintype H] [Zero H] [DecidableEq H] (u v : H → k)
    (es : τ S = ∑ i ∈ Finset.univ.erase (0 : H), u i)
    (eq : (2 * traceGenericY E.toAffine)^2 =
      4*(traceGenericX E.toAffine)^3-algebraMap k E.toAffine.FunctionField A*
        traceGenericX E.toAffine-algebraMap k E.toAffine.FunctionField B) :
    let ι := algebraMap k E.toAffine.FunctionField
    ∃ D : Derivation k E.toAffine.FunctionField E.toAffine.FunctionField,
      D (traceGenericX E.toAffine) = 2 * traceGenericY E.toAffine ∧
      D (2 * traceGenericY E.toAffine) =
        6*(traceGenericX E.toAffine)^2-ι A/2 ∧
      ι (τ α) ≠ 0 ∧ D (ι (τ α)) = 0 ∧
      (∀ i, i ≠ 0 → D (ι (u i)) = 0) ∧
      (∀ i, i ≠ 0 → D (ι (v i)) = 0) ∧
      ι (τ S) = ∑ i ∈ Finset.univ.erase (0 : H), ι (u i) := by
  intro ι
  obtain ⟨D, dx, dy⟩ := firstVeluClassGeneric E A B eq
  refine ⟨D, dx, dy, ?_, D.map_algebraMap (τ α),
    fun i _ => D.map_algebraMap (u i), fun i _ => D.map_algebraMap (v i), ?_⟩
  · intro h
    apply ha
    apply τ.injective
    apply ι.injective
    rw [map_zero, map_zero]
    exact h
  · rw [es, map_sum]

#print axioms specialN7GenericColumns23
end Q484.Crystal.NeroFirstCopy
