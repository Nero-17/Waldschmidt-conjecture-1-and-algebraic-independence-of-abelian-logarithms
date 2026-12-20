import Q484.CrystalFull.TransportArrowPair20
namespace Q484.Crystal
variable {R K : Type*} [CommRing R] [Field K] {p r : ℕ} [Fact p.Prime]
  [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
  {A B C D W Z : WeierstrassCurve.Affine R}
  [A.IsElliptic] [B.IsElliptic] [C.IsElliptic] [D.IsElliptic] [W.IsElliptic] [Z.IsElliptic]
local notation "J" => Ideal.span {(p:R)}
set_option maxHeartbeats 2900000

theorem transport_arrow_per_row28 (hv : ¬ IsUnit (p:R)) (ι : R →+* K)
    (X Y : Matrix (Fin 2) (Fin 2) R) (S T : Matrix (Fin 2) (Fin 2) K)
    (a b c d : K) (hs : IsUnit S) (ht : IsUnit T)
    (l : TraceFrobRelated p r A W) (j : TraceFrobRelated p r B W)
    (k : TraceFrobRelated p r C Z) (t : TraceFrobRelated p r D Z)
    (hl : IsUnit ((l.matrix hv).map ι)) (hk : IsUnit ((k.matrix hv).map ι))
    (el : (l.matrix hv).map ι * traceGauge (-a) * S⁻¹ = (j.matrix hv).map ι * traceGauge (-b))
    (ek : (k.matrix hv).map ι * traceGauge (-c) * T⁻¹ = (t.matrix hv).map ι * traceGauge (-d))
    (sq : ∀ n : ℕ, let π := Ideal.Quotient.mk (J^(n+1))
      let g := traceTransportPadicPD p (R ⧸ J^(n+1))
      ∀ v, v = (1,0) ∨ v = (0,1) → ∃ (P : TraceFrobAction g (p^(n+1)) (A.map π) (W.map π) (p^r))
        (Q : TraceFrobAction g (p^(n+1)) (B.map π) (W.map π) (p^r))
        (U : TraceFrobAction g (p^(n+1)) (C.map π) (Z.map π) (p^r))
        (V : TraceFrobAction g (p^(n+1)) (D.map π) (Z.map π) (p^r)), ∃ q,
        ((U.coords v).1 * (X.map π) 0 0 + (U.coords v).2 * (X.map π) 1 0,
         (U.coords v).1 * (X.map π) 0 1 + (U.coords v).2 * (X.map π) 1 1) = P.coords q ∧
        ((V.coords v).1 * (Y.map π) 0 0 + (V.coords v).2 * (Y.map π) 1 0,
         (V.coords v).1 * (Y.map π) 0 1 + (V.coords v).2 * (Y.map π) 1 1) = Q.coords q) :
    traceGauge d * Y.map ι * traceGauge (-b) * S = T * (traceGauge c * X.map ι * traceGauge (-a)) := by
  apply transport_arrow_pair20 hv ι X Y S T a b c d hs ht l j k t hl hk el ek
  intro n π g
  obtain ⟨P,Q,U,V,_⟩ := sq n (1,0) (.inl rfl)
  refine ⟨P,Q,U,V,?_⟩
  intro v hv'
  obtain ⟨P',Q',U',V',q,hx,hy⟩ := sq n v hv'
  have eqCoord {H G : WeierstrassCurve.Affine R} [H.IsElliptic] [G.IsElliptic]
      (h : TraceFrobRelated p r H G)
      (F F' : TraceFrobAction g (p^(n+1)) (H.map π) (G.map π) (p^r)) :
      F.coords = F'.coords := by
    have eqm : F.matrix = F'.matrix := by
      exact (trace_complete_frob_reduce H G hv r h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 n _ F).symm.trans
        (trace_complete_frob_reduce H G hv r h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 n _ F')
    change traceTransportRowMatrix F.coords = traceTransportRowMatrix F'.coords at eqm
    apply LinearMap.ext
    intro w
    rw [traceTransportRowMatrix_apply F.coords w,
        traceTransportRowMatrix_apply F'.coords w]
    exact congrArg (fun H : Matrix (Fin 2) (Fin 2) (R ⧸ J^(n+1)) =>
      (w.1 * H 0 0 + w.2 * H 1 0, w.1 * H 0 1 + w.2 * H 1 1)) eqm
  refine ⟨q,?_⟩
  rw [eqCoord l P P',eqCoord j Q Q',eqCoord k U U',eqCoord t V V']
  exact ⟨hx,hy⟩
#print axioms transport_arrow_per_row28
end Q484.Crystal
