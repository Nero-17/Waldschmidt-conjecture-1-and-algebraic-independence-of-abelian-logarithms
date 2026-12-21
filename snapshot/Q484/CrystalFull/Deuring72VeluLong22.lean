import Q484.CrystalFull.Deuring72VeluIntegral
import Q484.Crystal.TraceChangePoint

namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 1600000

theorem deuring72_velu_long22 {R K L : Type} [CommRing R] [Field K] [DecidableEq K]
    [Field L] [DecidableEq L] [Infinite L] [IsAlgClosed L]
    (i : R →+* K) (π : R →+* L) (E : WeierstrassCurve K) [E.IsElliptic]
    (V W : WeierstrassCurve L) [V.IsElliptic] [W.IsElliptic]
    [DecidableEq V.toAffine.FunctionField] [DecidableEq W.toAffine.FunctionField]
    (r : E.toAffine.Point →+ V.toAffine.Point) (hr : TracePointResidue i π E V r)
    (A : TraceAtlas V.toAffine) (B : TraceAtlas W.toAffine) (φ : V.toAffine.Point →+ W.toAffine.Point)
    [Fintype (Multiplicative φ.ker)] [Finite φ.ker]
    (pull : W.toAffine.FunctionField →ₐ[L] V.toAffine.FunctionField) (ev : tracePullEval A φ pull)
    (degree : letI := pull.toRingHom.toAlgebra;
      Module.finrank W.toAffine.FunctionField V.toAffine.FunctionField = Nat.card φ.ker)
    (H : AddSubgroup E.toAffine.Point) (f : H ≃+ φ.ker) (hf : ∀ x, (f x).val = r x.val)
    (X₀ Y₀ : R) :
    ∃ v : VariableChange L, ∀ P : E.toAffine.Point, φ (r P) ≠ 0 → ∃ X Y : R,
      i X = (∑ j : Multiplicative φ.ker, affineCoords E.toAffine (P + (f.symm j.toAdd).val) false) - i X₀ ∧
      i Y = (∑ j : Multiplicative φ.ker, affineCoords E.toAffine (P + (f.symm j.toAdd).val) true) - i Y₀ ∧
      traceChangeX v (π X) = affineCoords W.toAffine (φ (r P)) false ∧
      traceChangeY v (π X) (π Y) = affineCoords W.toAffine (φ (r P)) true := by
  obtain ⟨a,b,c,d,e,ha,hc,he,h⟩ := deuring72_velu_integral i π E V W r hr A B φ pull ev degree H f hf
  let u := Units.mk0 (c / a) (div_ne_zero hc ha)
  have sq : (u : L)^2 = a := by
    change (c / a)^2 = a
    rw [div_pow, he, div_eq_iff (pow_ne_zero 2 ha)]
    ring
  have cu : (u : L)^3 = c := by
    rw [pow_succ, sq]
    change a * (c / a) = c
    rw [mul_comm, div_mul_cancel₀ c ha]
  let v : VariableChange L := ⟨u, b - π X₀, d / a, e - π Y₀⟩
  refine ⟨v, ?_⟩
  intro P hp
  obtain ⟨X,Y,hX,hY,hx,hy⟩ := h P hp
  refine ⟨X-X₀,Y-Y₀,by rw [map_sub,hX],by rw [map_sub,hY],?_,?_⟩
  · change (↑(u⁻¹) : L)^2 * (π (X-X₀) - (b - π X₀)) = _
    rw [map_sub,hx,sub_sub_sub_cancel_right,add_sub_cancel_right,← sq,← mul_assoc,
      ← mul_pow,Units.inv_mul,one_pow,one_mul]
  · change (↑(u⁻¹) : L)^3 * (π (Y-Y₀) - d / a * (π (X-X₀) - (b - π X₀)) - (e - π Y₀)) = _
    rw [map_sub,map_sub,hy,hx,sub_sub_sub_cancel_right,add_sub_cancel_right,
      ← mul_assoc (d / a),div_mul_cancel₀ d ha]
    have cancel (x y : L) : c*y + d*x + e - π Y₀ - d*x - (e - π Y₀) = c*y := by ring
    rw [cancel,← cu,← mul_assoc,← mul_pow,Units.inv_mul,one_pow,one_mul]

#print axioms deuring72_velu_long22
end Q484.CrystalFull
