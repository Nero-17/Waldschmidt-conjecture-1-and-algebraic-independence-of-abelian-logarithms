import Q484.Crystal.ExceptionNeroFirstPeriodMarkKernel
import Q484.Crystal.ExceptionNeroFirstPeriodMarkActual
import Q484.Crystal.TraceSurjective
import Q484.MixedSlots.FirstPeriodLocalOrder

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 3000000

theorem firstPeriodMarkNative {L G : Type} [Field L] [DecidableEq L] [Infinite L]
    [IsAlgClosed L] [AddCommGroup G] {F : WeierstrassCurve.Affine L}
    (V W : WeierstrassCurve L) [F.IsElliptic] [V.IsElliptic] [W.IsElliptic]
    [DecidableEq F.FunctionField] [DecidableEq V.toAffine.FunctionField]
    [DecidableEq W.toAffine.FunctionField]
    (A : TraceAtlas F) (B : TraceAtlas V.toAffine) (D : TraceAtlas W.toAffine)
    (q : F.Point →+ V.toAffine.Point) (β : W.toAffine.Point →+ W.toAffine.Point)
    (src : F.Point ≃+ W.toAffine.Point)
    (red : G →+ F.Point) (H : AddSubgroup G) (hq : q.ker = H.map red)
    (hH : ∀ x, x ∈ H ↔ 4900 • x = 0 ∧ β (src (red x)) = 0)
    (good : ∃ e : killedBy 4900 G ≃+ killedBy 4900 W.toAffine.Point,
      ∀ x, (e x).val = src (red x.val))
    (i : Fin 4) (order : Nat.card β.ker = firstDenominator i ^ 2)
    (p : V.toAffine.FunctionField →ₐ[L] F.FunctionField) (ep : tracePullEval A q p)
    (r : W.toAffine.FunctionField →ₐ[L] F.FunctionField)
    (er : tracePullEval A (β.comp src.toAddMonoidHom) r)
    (dp : letI := p.toRingHom.toAlgebra
          Module.finrank V.toAffine.FunctionField F.FunctionField = Nat.card q.ker)
    (dr : letI := r.toRingHom.toAlgebra
          Module.finrank W.toAffine.FunctionField F.FunctionField =
            Nat.card (β.comp src.toAddMonoidHom).ker) :
    ∃ (b : V.toAffine.Point ≃+ W.toAffine.Point) (v : VariableChange L),
      v • V = W ∧ (∀ P, b (q P) = β (src P)) ∧
      (∀ x, x ≠ 0 →
        affineCoords W.toAffine (b x) false = traceChangeX v (affineCoords V.toAffine x false) ∧
        affineCoords W.toAffine (b x) true = traceChangeY v (affineCoords V.toAffine x false)
          (affineCoords V.toAffine x true)) ∧
      ∀ b' : V.toAffine.Point ≃+ W.toAffine.Point, (∀ P, b' (q P) = β (src P)) → b' = b := by
  classical
  haveI : Finite β.ker := Nat.finite_of_card_ne_zero (by
    rw [order]
    exact pow_ne_zero _ (firstDenominator_ne i))
  have kill (y) (hy : β y = 0) : 4900 • y = 0 := by
    have h : Nat.card β.ker • (⟨y,hy⟩ : β.ker) = 0 := card_nsmul_eq_zero'
    have h' : Nat.card β.ker • y = 0 := congrArg Subtype.val h
    have dv : Nat.card β.ker ∣ 4900 := by rw [order]; fin_cases i <;> decide
    obtain ⟨n,hn⟩ := dv
    rw [hn,mul_comm,mul_smul,h',smul_zero]
  have hk := firstPeriodMarkKernelNative red src β q H hq hH good kill
  haveI : Finite (β.comp src.toAddMonoidHom).ker :=
    Finite.of_injective (fun x => (⟨src x.val,x.property⟩ : β.ker))
      (fun _ _ h => Subtype.ext (src.injective (congrArg Subtype.val h)))
  haveI : Finite q.ker := by rw [hk]; infer_instance
  letI := Fintype.ofFinite (Multiplicative q.ker)
  letI := Fintype.ofFinite (Multiplicative (β.comp src.toAddMonoidHom).ker)
  exact firstPeriodMarkActual V W A B D q (β.comp src.toAddMonoidHom) p ep r er dp dr hk
    (trace_surjective A B q p ep) (trace_surjective A D _ r er)

#print axioms firstPeriodMarkNative
end Q484.Crystal.NeroFirstCopy
