import Q484.Crystal.TraceTransportFrobComposePoints
import Q484.Crystal.TraceTransportRealizedCompose
import Q484.Crystal.TraceTransportOverlapLocalization

namespace Q484.Crystal
universe u
variable {R : Type u} [CommRing R] {D₀ : Ideal R} {N : ℕ}
  {g : DividedPowers D₀} {A B W : WeierstrassCurve.Affine R}

noncomputable section
scoped instance traceActionInfinity (V : WeierstrassCurve.Affine R) :
    Algebra (pdInfinityRing V) (pdAffineIntersection V) := traceTransportOverlapAlgebra V

scoped instance traceActionTower (V : WeierstrassCurve.Affine R) :
    IsScalarTower R (pdInfinityRing V) (pdAffineIntersection V) := trace_transport_overlap_tower V

abbrev TraceFrobCover (D₀ : Ideal R) (A W : WeierstrassCurve.Affine R) (q : ℕ) :=
  PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
    A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A)
    (TraceFrobU D₀ A W q) (TraceFrobV D₀ A W q) (TraceFrobU D₀ A W q ⊕ TraceFrobV D₀ A W q)

set_option maxHeartbeats 3000000 in
structure TraceFrobAction (g : DividedPowers D₀) (N : ℕ)
    (A W : WeierstrassCurve.Affine R) (q : ℕ) where
  cover : TraceFrobCover D₀ A W q
  affine : ∀ i, cover.left.f i (traceFrobX W) = i.val.1 ∧ cover.left.f i (traceFrobY W) = i.val.2
  infinity : ∀ i, cover.right.f i (traceFrobT W) = i.val.1 ∧ cover.right.f i (traceFrobZ W) = i.val.2
  real : cover.realized g N
  start : TraceFrobU D₀ A W q
  stop : TraceFrobV D₀ A W q

set_option maxHeartbeats 6500000 in
theorem TraceFrobAction.comp [W.IsElliptic] {p r s : ℕ}
    (P : TraceFrobAction g N B W (p^s)) (Q : TraceFrobAction g N A B (p^r))
    (H : TraceFrobAction g N A W (p^(r+s))) :
    H.cover.homologyMap H.start H.stop =
      (Q.cover.homologyMap Q.start Q.stop).comp (P.cover.homologyMap P.start P.stop) := by
  letI := trace_transport_overlap_localization W
  obtain ⟨i,hi⟩ := trace_transport_frob_compose_u D₀ A B W p r s
    (Q.cover.left.f Q.start) (P.cover.left.f P.start) Q.start P.start
    (Q.affine _) (P.affine _) H.cover.left.f H.affine
  obtain ⟨j,hj⟩ := trace_transport_frob_compose_v D₀ A B W p r s
    (Q.cover.right.f Q.stop) (P.cover.right.f P.stop) Q.stop P.stop
    (Q.infinity _) (P.infinity _) H.cover.right.f H.infinity
  rw [H.cover.homology_independent i j H.start H.stop]
  exact trace_transport_realized_compose P.cover Q.cover H.cover
    P.start P.stop Q.start Q.stop i j P.real Q.real H.real
    (fun x => DFunLike.congr_fun hi.symm x) (fun x => DFunLike.congr_fun hj.symm x)
    W (traceFrobY W) (traceFrobZ W)

end
end Q484.Crystal

