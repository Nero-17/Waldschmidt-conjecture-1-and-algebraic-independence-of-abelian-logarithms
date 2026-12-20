import Q484.CrystalFull.TransportArrowSelected20

namespace Q484.Crystal

theorem transport_arrow_rows20 {S : Type*} [CommRing S]
    (L U P : (S × S) →ₗ[S] (S × S)) (X : Matrix (Fin 2) (Fin 2) S)
    (h : ∀ v : S × S, v = (1,0) ∨ v = (0,1) →
      ((U v).1 * X 0 0 + (U v).2 * X 1 0, (U v).1 * X 0 1 + (U v).2 * X 1 1) = P (L v)) :
    traceTransportRowMatrix U * X = traceTransportRowMatrix L * traceTransportRowMatrix P := by
  rw [← traceTransportRowMatrix_comp]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [traceTransportRowMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      (h (1,0) (.inl rfl)).symm, (h (0,1) (.inr rfl)).symm]

variable {R K : Type*} [CommRing R] [Field K] {p r : ℕ} [Fact p.Prime]
  [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
  {A B C D W Z : WeierstrassCurve.Affine R}
  [A.IsElliptic] [B.IsElliptic] [C.IsElliptic] [D.IsElliptic] [W.IsElliptic] [Z.IsElliptic]
local notation "J" => Ideal.span {(p:R)}
set_option maxHeartbeats 2900000

theorem transport_arrow_columns20 (hv : ¬ IsUnit (p:R)) (ι : R →+* K)
    (X Y : Matrix (Fin 2) (Fin 2) R) (S T : Matrix (Fin 2) (Fin 2) K)
    (a b c d : K) (hs : IsUnit S) (ht : IsUnit T)
    (l : TraceFrobRelated p r A W) (j : TraceFrobRelated p r B W)
    (k : TraceFrobRelated p r C Z) (t : TraceFrobRelated p r D Z)
    (hl : IsUnit ((l.matrix hv).map ι)) (hk : IsUnit ((k.matrix hv).map ι))
    (el : (l.matrix hv).map ι * traceGauge (-a) * S⁻¹ = (j.matrix hv).map ι * traceGauge (-b))
    (ek : (k.matrix hv).map ι * traceGauge (-c) * T⁻¹ = (t.matrix hv).map ι * traceGauge (-d))
    (sq : ∀ n : ℕ, let π := Ideal.Quotient.mk (J^(n+1))
      let g := traceTransportPadicPD p (R ⧸ J^(n+1))
      ∃ (P : TraceFrobAction g (p^(n+1)) (A.map π) (W.map π) (p^r))
        (Q : TraceFrobAction g (p^(n+1)) (B.map π) (W.map π) (p^r))
        (U : TraceFrobAction g (p^(n+1)) (C.map π) (Z.map π) (p^r))
        (V : TraceFrobAction g (p^(n+1)) (D.map π) (Z.map π) (p^r))
        (F : (curveCech (R ⧸ J^(n+1)) (WeierstrassCurve.Affine.CoordinateRing (Z.map π))
          (pdInfinityRing (Z.map π)) (pdAffineIntersection (Z.map π))).homology →ₗ[R ⧸ J^(n+1)]
          (curveCech (R ⧸ J^(n+1)) (WeierstrassCurve.Affine.CoordinateRing (W.map π))
          (pdInfinityRing (W.map π)) (pdAffineIntersection (W.map π))).homology),
      let L := (traceTransportBasis (W.map π)).equiv.symm.toLinearMap.comp
        (F.comp (traceTransportBasis (Z.map π)).equiv.toLinearMap)
      ∀ v, v = (1,0) ∨ v = (0,1) →
        ((U.coords v).1 * (X.map π) 0 0 + (U.coords v).2 * (X.map π) 1 0,
         (U.coords v).1 * (X.map π) 0 1 + (U.coords v).2 * (X.map π) 1 1) = P.coords (L v) ∧
        ((V.coords v).1 * (Y.map π) 0 0 + (V.coords v).2 * (Y.map π) 1 0,
         (V.coords v).1 * (Y.map π) 0 1 + (V.coords v).2 * (Y.map π) 1 1) = Q.coords (L v)) :
    traceGauge d * Y.map ι * traceGauge (-b) * S = T * (traceGauge c * X.map ι * traceGauge (-a)) := by
  apply transport_arrow_selected20 hv ι X Y S T a b c d hs ht l j k t hl hk el ek
  intro n π g
  obtain ⟨P,Q,U,V,F,h⟩ := sq n
  let L := (traceTransportBasis (W.map π)).equiv.symm.toLinearMap.comp
    (F.comp (traceTransportBasis (Z.map π)).equiv.toLinearMap)
  refine ⟨P,Q,U,V,traceTransportRowMatrix L,?_,?_⟩
  · exact transport_arrow_rows20 L U.coords P.coords (X.map π) (fun v e => (h v e).1)
  · exact transport_arrow_rows20 L V.coords Q.coords (Y.map π) (fun v e => (h v e).2)

#print axioms transport_arrow_rows20
#print axioms transport_arrow_columns20
end Q484.Crystal
