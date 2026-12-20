import Q484.CrystalFull.TransportArrowJointClass29
namespace Q484.Crystal
open Filter
variable {R K : Type*} [CommRing R] [Field K] {p r : ℕ} [Fact p.Prime]
  [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
  {A B C D W Z : WeierstrassCurve.Affine R}
  [A.IsElliptic] [B.IsElliptic] [C.IsElliptic] [D.IsElliptic] [W.IsElliptic] [Z.IsElliptic]
local notation "J" => Ideal.span {(p:R)}
set_option maxHeartbeats 2900000

theorem transport_arrow_joint_taylor37 (hv : ¬ IsUnit (p:R)) (ι : R →+* K)
    (X Y : Matrix (Fin 2) (Fin 2) R) (S : Matrix (Fin 2) (Fin 2) K)
    (a b : K) (hs : IsUnit S)
    (src : ∀ᶠ m : ℕ in atTop, ∃ l : TraceFrobRelated p (r*m) A W,
      ∃ j : TraceFrobRelated p (r*m) B W, IsUnit ((l.matrix hv).map ι) ∧
      (l.matrix hv).map ι * traceGauge (-a) * S⁻¹ = (j.matrix hv).map ι * traceGauge (-b))
    (joint : ∀ᶠ m : ℕ in atTop,
    ∀ n : ℕ, let π := Ideal.Quotient.mk (J^(n+1))
      let g := traceTransportPadicPD p (R ⧸ J^(n+1))
      ∀ v, v = (1,0) ∨ v = (0,1) → ∃ (P : TraceFrobAction g (p^(n+1)) (A.map π) (W.map π) (p^(r*m)))
        (Q : TraceFrobAction g (p^(n+1)) (B.map π) (W.map π) (p^(r*m)))
        (U : TraceFrobAction g (p^(n+1)) (A.map π) (W.map π) (p^(r*m)))
        (V : TraceFrobAction g (p^(n+1)) (B.map π) (W.map π) (p^(r*m))), transportArrowJointClass29 P Q
        ((U.coords v).1 * (X.map π) 0 0 + (U.coords v).2 * (X.map π) 1 0,
         (U.coords v).1 * (X.map π) 0 1 + (U.coords v).2 * (X.map π) 1 1)
        ((V.coords v).1 * (Y.map π) 0 0 + (V.coords v).2 * (Y.map π) 1 0,
         (V.coords v).1 * (Y.map π) 0 1 + (V.coords v).2 * (Y.map π) 1 1) ) :
    (traceGauge a * X.map ι * traceGauge (-a)) * S⁻¹ =
      S⁻¹ * (traceGauge b * Y.map ι * traceGauge (-b)) := by
  have h : traceGauge b * Y.map ι * traceGauge (-b) * S =
      S * (traceGauge a * X.map ι * traceGauge (-a)) := by
    apply transport_arrow_joint_class29 (p:=p) (r:=r) (A:=A) (B:=B) (W:=W)
      (C:=A) (D:=B) (Z:=W) hv ι X Y S S a b a b hs hs
    filter_upwards [src, joint] with m hm hj
    obtain ⟨l,j,hl,el⟩ := hm
    exact ⟨l,j,l,j,hl,hl,el,el,hj⟩
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hs
  apply hs.mul_left_cancel
  rw [← mul_assoc, ← h, mul_assoc _ S S⁻¹, Matrix.mul_nonsing_inv _ hd, mul_one,
      ← mul_assoc S S⁻¹, Matrix.mul_nonsing_inv _ hd, one_mul]
#print axioms transport_arrow_joint_taylor37
end Q484.Crystal


