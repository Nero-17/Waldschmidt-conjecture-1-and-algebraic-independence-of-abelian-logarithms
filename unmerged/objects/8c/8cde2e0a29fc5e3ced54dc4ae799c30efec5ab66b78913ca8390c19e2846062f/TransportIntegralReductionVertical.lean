import Q484.CrystalFull.TransportAvoidKernelCoordinates
import Q484.CrystalFull.TransportAvoidKernelRings
import Q484.CrystalFull.TransportGraphCoprime
namespace Q484.Crystal
universe u
set_option maxHeartbeats 3000000
theorem transport_reference_vertical {k : Type u} [Field k] [DecidableEq k] [Infinite k] [IsAlgClosed k]
    (E : WeierstrassCurve k) [E.IsElliptic] [DecidableEq E.toAffine.FunctionField]
    (A : TraceAtlas E.toAffine) (q : k) :
    let V := (transportVertical q • E).toAffine
    ∃ f : pdAffineIntersection V →ₐ[k] E.toAffine.FunctionField,
      f (algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobX V)) = traceGenericX E.toAffine ∧
      f (algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobY V)) =
        traceGenericY E.toAffine - algebraMap k E.toAffine.FunctionField q ∧ Function.Injective f := by
  intro V
  obtain ⟨m,hx,hy⟩ := transport_vertical_coordinates E A q
  have ny := (transport_graph_coprime E (A.F 0) (traceGenericX E.toAffine) (traceGenericY E.toAffine) A.ox A.oy
    ((WeierstrassCurve.Affine.equation_iff ..).mp (trace_generic_nonsingular E.toAffine).1) q 1
    (by simp)).1
  obtain ⟨i,j,f,hf,ix,iy,_,_,af,_⟩ := transport_vertical_rings V m _ _ _ q hx hy rfl ny
  exact ⟨f,(af _).trans ix,(af _).trans iy,hf⟩

theorem transport_reference_nonzero_b {k : Type u} [Field k] (E : WeierstrassCurve.Affine k)
    (b : pdInfinityRing E) (h : IsCoprime (traceFrobZ E) b) : b ≠ 0 := by
  have hz := (pdInfinity_eval E (0:k) 0).trans (pdInfinity_origin (A:=k) E).1
  let g := AdjoinRoot.lift _ _ hz
  have e : g (traceFrobZ E) = 0 := AdjoinRoot.lift_root _ _ _
  intro he
  obtain ⟨x,y,hm⟩ := h
  have err := congrArg g hm
  rw [map_add,map_mul,map_mul,e,he,map_zero,map_one,mul_zero,mul_zero,add_zero] at err
  exact zero_ne_one err
#print axioms transport_reference_vertical
#print axioms transport_reference_nonzero_b
end Q484.Crystal
