import Q484.CrystalFull.TransportAvoidKernelInverse
import Q484.CrystalFull.TransportMarkingGenericCoords
import Q484.Crystal.TraceAtlas
namespace Q484.Crystal
universe u
variable {k : Type u} [Field k] [DecidableEq k] [Infinite k] [IsAlgClosed k]
theorem transport_vertical_coordinates (E : WeierstrassCurve k) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine) (c : k) :
    let W := (transportVertical c • E).toAffine
    ∃ m : W.FunctionField ≃ₐ[k] E.toAffine.FunctionField,
      m (traceGenericX W) = traceGenericX E.toAffine ∧
      m (traceGenericY W) = traceGenericY E.toAffine - algebraMap k E.toAffine.FunctionField c := by
  classical
  intro W
  obtain ⟨e,he,hi,h,_⟩ := transport_vertical_equiv E c
  obtain ⟨B⟩ := trace_atlas W
  obtain ⟨m,hm,_⟩ := trace_linear_equiv A B e he hi
  have g := transport_marking_generic_coords E (transportVertical c • E) A e (transportVertical c)
    (fun P hp => by simpa [traceChangeX,traceChangeY,transportVertical] using h P hp) m.toAlgHom hm
  refine ⟨m,?_⟩
  simp [transportVertical] at g
  exact g
#print axioms transport_vertical_coordinates
end Q484.Crystal
