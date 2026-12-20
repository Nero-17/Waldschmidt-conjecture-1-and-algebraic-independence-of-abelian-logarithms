import Q484.CrystalFull.TransportChartRange

namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 2400000

private theorem firstRangeEquivN7 {k B K : Type*} [Field k] [CommRing B] [Field K]
    [Algebra k B] [Algebra k K] (i : B →ₐ[k] K) (hi : Function.Injective i)
    (S : Subalgebra k K) (ri : i.range = S) :
    ∃ e : B ≃ₐ[k] S, ∀ b, (e b : K) = i b := by
  subst S
  exact ⟨AlgEquiv.ofInjective i hi, fun _ => rfl⟩

theorem firstDeuringResidueChartsN7 {k : Type*} [Field k]
    (W : WeierstrassCurve.Affine k) (hy : traceGenericY W ≠ 0) :
    let X := traceGenericX W
    let Y := traceGenericY W
    let A := Algebra.adjoin k ({X,Y} : Set W.FunctionField)
    let S := Algebra.adjoin k ({X/Y,Y⁻¹} : Set W.FunctionField)
    ∃ (i : W.CoordinateRing ≃ₐ[k] A) (g : pdInfinityRing W ≃ₐ[k] S),
      (i (traceFrobX W) : W.FunctionField) = X ∧
      (i (traceFrobY W) : W.FunctionField) = Y ∧
      (g (traceFrobT W) : W.FunctionField) = X/Y ∧
      (g (traceFrobZ W) : W.FunctionField) = Y⁻¹ := by
  intro X Y A S
  obtain ⟨i,hi⟩ := firstRangeEquivN7
    (IsScalarTower.toAlgHom k W.CoordinateRing W.FunctionField)
    (IsFractionRing.injective W.CoordinateRing W.FunctionField) A (transport_affine_range W)
  obtain ⟨j,hj,ht,hz,rj⟩ := transport_infinity_range W hy
  obtain ⟨g,hg⟩ := firstRangeEquivN7 j hj S rj
  exact ⟨i,g,hi _,hi _,(hg _).trans ht,(hg _).trans hz⟩

#print axioms firstDeuringResidueChartsN7
end Q484.Crystal.NeroFirstCopy
