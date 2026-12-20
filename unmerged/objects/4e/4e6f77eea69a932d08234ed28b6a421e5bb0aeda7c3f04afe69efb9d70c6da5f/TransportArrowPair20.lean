import Q484.CrystalFull.TransportArrowSelected20

namespace Q484.Crystal

theorem transport_arrow_pair_rows20 {S : Type*} [CommRing S]
    (U P : (S × S) →ₗ[S] (S × S)) (X : Matrix (Fin 2) (Fin 2) S)
    (q₀ q₁ : S × S)
    (h₀ : ((U (1,0)).1 * X 0 0 + (U (1,0)).2 * X 1 0,
           (U (1,0)).1 * X 0 1 + (U (1,0)).2 * X 1 1) = P q₀)
    (h₁ : ((U (0,1)).1 * X 0 0 + (U (0,1)).2 * X 1 0,
           (U (0,1)).1 * X 0 1 + (U (0,1)).2 * X 1 1) = P q₁) :
    traceTransportRowMatrix U * X = !![q₀.1,q₀.2; q₁.1,q₁.2] * traceTransportRowMatrix P := by
  rw [traceTransportRowMatrix_apply P q₀] at h₀
  rw [traceTransportRowMatrix_apply P q₁] at h₁
  simp only [Prod.mk.injEq] at h₀ h₁
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [traceTransportRowMatrix, Matrix.mul_apply, Fin.sum_univ_two, h₀.1, h₀.2, h₁.1, h₁.2]

variable {R K : Type*} [CommRing R] [Field K] {p r : ℕ} [Fact p.Prime]
  [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
  {A B C D W Z : WeierstrassCurve.Affine R}
  [A.IsElliptic] [B.IsElliptic] [C.IsElliptic] [D.IsElliptic] [W.IsElliptic] [Z.IsElliptic]
local notation "J" => Ideal.span {(p:R)}
set_option maxHeartbeats 2900000

theorem transport_arrow_pair20 (hv : ¬ IsUnit (p:R)) (ι : R →+* K)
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
        (V : TraceFrobAction g (p^(n+1)) (D.map π) (Z.map π) (p^r)), ∀ v, v = (1,0) ∨ v = (0,1) → ∃ q,
        ((U.coords v).1 * (X.map π) 0 0 + (U.coords v).2 * (X.map π) 1 0,
         (U.coords v).1 * (X.map π) 0 1 + (U.coords v).2 * (X.map π) 1 1) = P.coords q ∧
        ((V.coords v).1 * (Y.map π) 0 0 + (V.coords v).2 * (Y.map π) 1 0,
         (V.coords v).1 * (Y.map π) 0 1 + (V.coords v).2 * (Y.map π) 1 1) = Q.coords q) :
    traceGauge d * Y.map ι * traceGauge (-b) * S = T * (traceGauge c * X.map ι * traceGauge (-a)) := by
  apply transport_arrow_selected20 hv ι X Y S T a b c d hs ht l j k t hl hk el ek
  intro n π g
  obtain ⟨P,Q,U,V,h⟩ := sq n
  obtain ⟨q₀,hi,hj⟩ := h (1,0) (.inl rfl)
  obtain ⟨q₁,hk',ht'⟩ := h (0,1) (.inr rfl)
  refine ⟨P,Q,U,V,!![q₀.1,q₀.2; q₁.1,q₁.2],?_,?_⟩
  · exact transport_arrow_pair_rows20 U.coords P.coords (X.map π) q₀ q₁ hi hk'
  · exact transport_arrow_pair_rows20 V.coords Q.coords (Y.map π) q₀ q₁ hj ht'

#print axioms transport_arrow_pair_rows20
#print axioms transport_arrow_pair20
end Q484.Crystal
