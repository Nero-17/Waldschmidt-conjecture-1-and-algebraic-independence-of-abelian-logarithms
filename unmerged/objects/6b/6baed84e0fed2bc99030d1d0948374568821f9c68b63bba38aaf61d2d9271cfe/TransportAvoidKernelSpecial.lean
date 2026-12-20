import Q484.CrystalFull.TransportAvoidKernelPair
import Q484.CrystalFull.TransportAvoidKernelCoordinates
import Q484.CrystalFull.TransportLiftSquareOpens
namespace Q484.Crystal
open Q484.CrystalFull
universe u
variable {k : Type u} [Field k] [DecidableEq k] [Infinite k] [IsAlgClosed k]
set_option maxHeartbeats 3500000
theorem transport_vertical_special {ι : Type*} [Finite ι] (E : WeierstrassCurve k) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (β : ι → AddMonoid.End E.toAffine.Point) (T : ι → Bool × Bool → MvPolynomial Bool k)
    (g : ∀ i, represents E (T i) (β i)) :
    ∃ c : k, let W := (transportVertical c • E).toAffine
      ∀ i, (∀ P, P ≠ 0 → β i P = 0 →
        affineCoords E.toAffine P true - c ≠ 0 ∧ affineCoords E.toAffine (-P) true - c ≠ 0) ∧
      ∃ (B : pdInfinityRing W) (e d : W.CoordinateRing) (n : ℕ),
        IsCoprime (traceFrobZ W) B ∧ IsCoprime (traceFrobY W * e) d ∧
        traceTransportOverlapMap W B =
          (algebraMap W.CoordinateRing (pdAffineIntersection W) e)^3 * traceTransportOverlapMap W (traceFrobZ W)^n := by
  obtain ⟨c,h⟩ := transport_lift_opens E A β T g
  obtain ⟨m,hx,hy⟩ := transport_vertical_coordinates E A c
  refine ⟨c,?_⟩
  intro W i
  obtain ⟨avoid,pull,d,e,t,n,_,ht,_,_,cp,hb,hn,_,_,_,_,_,_,cop,_⟩ := h i
  have nt : t.val ≠ 0 := by
    have co := transport_graph_coprime E (A.F 0) (traceGenericX E.toAffine) (traceGenericY E.toAffine) A.ox A.oy
      ((WeierstrassCurve.Affine.equation_iff ..).mp (trace_generic_nonsingular E.toAffine).1) c _ hn
    exact fun hz => co.1 (ht.symm.trans hz)
  obtain ⟨B,e',d',hz,hd,eq⟩ := transport_vertical_pair W m _ _ t.val c hx (hy.trans ht.symm) ht nt
    d e t ⟨_,hb⟩ ⟨_,Algebra.subset_adjoin (by simp)⟩ n rfl rfl cp (cop hb) rfl
  exact ⟨avoid,B,e',d',n,hz,hd,eq⟩
#print axioms transport_vertical_special
end Q484.Crystal
