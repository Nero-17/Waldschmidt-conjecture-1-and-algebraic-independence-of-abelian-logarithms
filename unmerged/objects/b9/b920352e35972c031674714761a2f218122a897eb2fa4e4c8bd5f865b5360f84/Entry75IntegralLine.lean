import Q484.CrystalFull.TransportIntegralLines
import Q484.CrystalFull.TransportLineDiagonal

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull IsLocalRing WeierstrassCurve

set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency true

theorem entry75MarkingForward {k : Type*} [Field k] [DecidableEq k]
    (D Y : WeierstrassCurve k) [D.IsElliptic] [Y.IsElliptic]
    (v : VariableChange k) (hv : v • D = Y) (f : D.toAffine.Point ≃+ Y.toAffine.Point)
    (heq : ∀ y, HEq (traceChangePoint D v (f.symm y)) y) :
    ∀ x : D.toAffine.Point, x ≠ 0 →
      affineCoords Y.toAffine (f x) false = traceChangeX v (affineCoords D.toAffine x false) ∧
      affineCoords Y.toAffine (f x) true = traceChangeY v (affineCoords D.toAffine x false)
        (affineCoords D.toAffine x true) := by
  subst Y
  intro x hx
  have h := heq (f x)
  rw [f.symm_apply_apply] at h
  rw [← eq_of_heq h]
  cases x with
  | zero => exact (hx rfl).elim
  | some x y h => exact ⟨rfl,rfl⟩

theorem entry75IntegralLine {K : Type} [Field K] [CharZero K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    {F M : IntermediateField ℚ K} (le : F ≤ M)
    (V : WeierstrassCurve (integralPart B.toSubring F))
    (U : Bool × Bool → MvPolynomial Bool (integralPart B.toSubring F))
    (E : WeierstrassCurve K) [E.IsElliptic]
    (D Y : WeierstrassCurve (ResidueField B)) [D.IsElliptic] [Y.IsElliptic]
    (β : AddMonoid.End Y.toAffine.Point) (a : AddMonoid.End E.toAffine.Point) (hV : V.IsElliptic)
    (he : V.map (B.toSubring.subtype.comp (integralPart B.toSubring F).subtype) = E)
    (hd : V.map ((residue B).comp (integralPart B.toSubring F).subtype) = D)
    (ha : represents E (MvPolynomial.map (B.toSubring.subtype.comp
      (integralPart B.toSubring F).subtype) ∘ U) a)
    (v : VariableChange (integralPart B.toSubring F))
    (hv : v.map ((residue B).comp (integralPart B.toSubring F).subtype) • D = Y)
    (f : D.toAffine.Point ≃+ Y.toAffine.Point)
    (heq : ∀ y, HEq (traceChangePoint D (v.map ((residue B).comp
      (integralPart B.toSubring F).subtype)) (f.symm y)) y)
    (Q : (Matrix (Fin 2) (Fin 2) M)ˣ) (lift : LiftShortAction E a (Q.val.map M.val))
    (hns : ∀ n : ℤ, ∃ x, a x ≠ n • x)
    (r : E.toAffine.Point →+ D.toAffine.Point) (hs : Function.Surjective r)
    (hr : TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E D r)
    (powers : ∀ n : ℕ, ∀ x, f (r ((a ^ n) x)) = (β ^ n) (f (r x))) :
    let j := (integralPart B.toSubring F).subtype
    let w := (v.map j).map (algebraMap B K)
    ∃ d : (Matrix (Fin 2) (Fin 2) M)ˣ, TransportIntegralLine B F M Y β V v Q d ∧
      d.val.map M.val = !![(w.u:K),0;0,(↑w.u⁻¹:K)] ∧
      d.inv.map M.val = !![(↑w.u⁻¹:K),0;0,(w.u:K)] := by
  intro j w
  obtain ⟨d,dd,di⟩ := transport_line_diagonal B le v
  refine ⟨d,?_,dd,di⟩
  have hf := entry75MarkingForward D Y _ hv f heq
  have gen : (V.map j).map (algebraMap B K) = E := (WeierstrassCurve.map_map _ _ _).trans he
  clear he
  subst E
  exact ⟨hV,D,inferInstance,a,U,r,f,(WeierstrassCurve.map_map _ _ _).trans hd,
    hv,hf,ha,hns,lift,hs,hr,powers,dd,di⟩

theorem entry75IntegralLineConj {K : Type} [Field K] [CharZero K]
    {M : IntermediateField ℚ K} (Q d : (Matrix (Fin 2) (Fin 2) M)ˣ)
    {C D : Matrix (Fin 2) (Fin 2) K}
    (dd : d.val.map M.val = C) (di : d.inv.map M.val = D) :
    (d * Q * d⁻¹).val.map M.val = C * Q.val.map M.val * D := by
  rw [Units.val_mul,Units.val_mul,Matrix.map_mul,Matrix.map_mul,dd]
  change _ * d.inv.map M.val = _
  rw [di]

#print axioms entry75IntegralLineConj
#print axioms entry75IntegralLine
end Q484.JointCrystal


