import Q484.CrystalFull.TransportFiniteFunctor
namespace Q484.Crystal
open Q484.CrystalFull IsLocalRing Filter
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option quotPrecheck false
local notation "Ball" => traceTransportBall K
local notation "emb" => (traceTransportBall K).subtype
set_option maxHeartbeats 8500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true

theorem exceptionArrowTranspose {L : Type} [Field L]
    (S X Y : Matrix (Fin 2) (Fin 2) L) (det : (S⁻¹).det = 1)
    (h : Y * S = S * X) :
    (S⁻¹).transpose * X.transpose = Y.transpose * (S⁻¹).transpose := by
  have u : IsUnit S.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, inv_eq_one] at det
    rw [det]
    exact isUnit_one
  have hi : X * S⁻¹ = S⁻¹ * Y := by
    calc
      _ = S⁻¹ * (S * X) * S⁻¹ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ u, one_mul]
      _ = _ := by rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ u, mul_one]
  rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hi]

theorem exceptionFiniteFunctor (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K]
    (A B : WeierstrassCurve Ball) [A.IsElliptic] [B.IsElliptic]
    (ab : B.map (residue _) = A.map (residue _)) :
    letI := transport_ball_algebra p K
    letI := transportFiniteComplete (K:=K) p
    ∃ (r : ℕ), Nat.card (ResidueField Ball) = p^r ∧
    ∃ (hball : ¬ IsUnit (p:Ball)) (W Z : WeierstrassCurve Ball)
      (_ : W.IsElliptic) (_ : Z.IsElliptic),
      W.map (residue _) = A.map (residue _) ∧ Z.map (residue _) = A.map (residue _) ∧
    ∃ S, TransportLineIntrinsic A B S ∧ (S⁻¹).det = 1 ∧
      (∀ X, CrystalShortCompare p r A B W X ↔ X = S⁻¹) ∧
    ∀ X Y : Matrix (Fin 2) (Fin 2) Ball,
    (∀ᶠ m : ℕ in atTop,
      ∀ (l : TraceFrobRelated p (r*m) A W) (j : TraceFrobRelated p (r*m) B W)
        (k : TraceFrobRelated p (r*m) A Z) (t : TraceFrobRelated p (r*m) B Z) (n : ℕ),
      let π := Ideal.Quotient.mk ((Ideal.span {(p:Ball)})^(n+1))
      TransportArrowCrys ((l.matrix hball).map π) ((j.matrix hball).map π)
        ((k.matrix hball).map π) ((t.matrix hball).map π) (X.map π) (Y.map π)) →
    (S⁻¹).transpose * (traceGauge (transportShortEntry A) * X.map emb *
      traceGauge (-transportShortEntry A)).transpose =
    (traceGauge (transportShortEntry B) * Y.map emb * traceGauge (-transportShortEntry B)).transpose *
      (S⁻¹).transpose := by
  letI := transport_ball_algebra p K
  letI := transportFiniteComplete (K:=K) p
  obtain ⟨r,cr,hball,W,Z,gw,gz,hw,hz,S,T,hs,ht,ds,dt,cs,ct,sq⟩ :=
    transportFiniteFunctor p A B A B ab ab
  have nz : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have sm : ‖(p : K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K),norm_algebraMap,norm_one,mul_one]
    exact Padic.norm_p_lt_one
  have same := hs.unique ht ab.symm p nz sm
  subst T
  refine ⟨r,cr,hball,W,Z,gw,gz,hw,hz,S,hs,ds,cs,?_⟩
  intro X Y step
  exact exceptionArrowTranspose S _ _ ds (sq X Y step)

#print axioms exceptionFiniteFunctor
end Q484.Crystal
