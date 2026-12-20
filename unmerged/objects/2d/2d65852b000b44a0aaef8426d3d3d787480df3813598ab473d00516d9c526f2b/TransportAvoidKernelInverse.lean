import Q484.CrystalFull.TransportAvoidKernel
import Q484.Crystal.TraceChangeRational
namespace Q484.Crystal
open WeierstrassCurve Q484.CrystalFull

noncomputable def transportVertical {R : Type*} [CommRing R] (c : R) : VariableChange R :=
  ⟨1,0,0,c⟩

theorem transport_vertical_inverse {R : Type*} [CommRing R] (E : WeierstrassCurve R) (c : R) :
    transportVertical (-c) • (transportVertical c • E) = E := by
  rw [← mul_smul]
  have he : transportVertical (-c) * transportVertical c = 1 := by
    ext <;> simp [transportVertical, VariableChange.mul_def, VariableChange.one_def]
  rw [he,one_smul]

variable {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k] [Infinite k]
    (E : WeierstrassCurve k) [E.IsElliptic] (c : k)

theorem transport_vertical_equiv :
    let Y := transportVertical c • E
    ∃ e : E.toAffine.Point ≃+ Y.toAffine.Point, traceLinearCoords e ∧ traceLinearCoords e.symm ∧
      (∀ P, P ≠ 0 → affineCoords Y.toAffine (e P) false = affineCoords E.toAffine P false ∧
        affineCoords Y.toAffine (e P) true = affineCoords E.toAffine P true - c) ∧
      ∀ Q, Q ≠ 0 → affineCoords E.toAffine (e.symm Q) false = affineCoords Y.toAffine Q false ∧
        affineCoords E.toAffine (e.symm Q) true = affineCoords Y.toAffine Q true + c := by
  intro Y
  let f : E.toAffine.Point →+ Y.toAffine.Point := traceChangeHom E (transportVertical c)
  have he (P : E.toAffine.Point) (hp : P ≠ 0) :
      affineCoords Y.toAffine (f P) false = affineCoords E.toAffine P false ∧
      affineCoords Y.toAffine (f P) true = affineCoords E.toAffine P true - c := by
    cases P with
    | zero => exact (hp rfl).elim
    | some x y h =>
      change traceChangeX (transportVertical c) x = x ∧ traceChangeY (transportVertical c) x y = y - c
      simp [traceChangeX,traceChangeY,transportVertical]
  have bij : Function.Bijective f := by
    constructor
    · apply (injective_iff_map_eq_zero f).mpr
      intro P hp
      cases P with
      | zero => rfl
      | some x y h => exact (show False from by
          change WeierstrassCurve.Affine.Point.some _ _ ((trace_change_iff E (transportVertical c) x y).mpr h) =
            WeierstrassCurve.Affine.Point.zero at hp
          contradiction).elim
    · intro Q
      cases Q with
      | zero => exact ⟨0,rfl⟩
      | some x y h =>
        have hn := (trace_change_iff E (transportVertical c) x (y+c)).mp (by
          simpa [traceChangeX,traceChangeY,transportVertical,Y] using h)
        refine ⟨.some x (y+c) hn, ?_⟩
        change traceChangePoint E (transportVertical c) (.some x (y+c) hn) = _
        simp [traceChangePoint,traceChangeX,traceChangeY,transportVertical]
        rfl
  let e := AddEquiv.ofBijective f bij
  have lin : traceLinearCoords e := by
    refine ⟨1,0,1,0,-c,fun P h => ?_⟩
    simp only [one_mul, zero_mul, add_zero, ← sub_eq_add_neg]
    exact he P h
  refine ⟨e,lin,inverse_linear_marking e lin,he,?_⟩
  intro Q hq
  obtain ⟨P,rfl⟩ := e.surjective Q
  rw [e.symm_apply_apply]
  have hp : P ≠ 0 := fun h => hq (h ▸ map_zero e)
  exact ⟨(he P hp).1.symm,by rw [show affineCoords Y.toAffine (e P) true = _ from (he P hp).2,sub_add_cancel]⟩

#print axioms transport_vertical_equiv
end Q484.Crystal
