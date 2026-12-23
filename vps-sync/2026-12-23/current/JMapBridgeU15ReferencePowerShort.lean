import Q484Recovery057
import Q484.CrystalFull.TransportFrobReference
namespace Q484.Crystal
open Q484.CrystalFull KaehlerDifferential
set_option maxHeartbeats 5500000

private theorem u15GaugePowers {K : Type} [Field K] (x : K)
    (F P : Matrix (Fin 2) (Fin 2) K)
    (once : P = traceGauge (-x) * F * traceGauge x) (n : ℕ) :
    P ^ n = traceGauge (-x) * F ^ n * traceGauge x := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mul_one, trace_gauge_neg_mul]
  | succ n ih =>
    rw [pow_succ, ih, once, pow_succ]
    simp only [mul_assoc]
    rw [← mul_assoc (traceGauge x) (traceGauge (-x)), trace_gauge_mul_neg, one_mul]

/- U15prime and U15basis: at the residue-degree power, use the actual
   chosen lift to identify a₁ and the endomorphism a, supply its LiftShortAction
   and the two primitive witnesses on every atlas, and use the reference
   transports b,c and w at that degree. No identification of lifts is inferred. -/
theorem u15ReferencePowerShort {R K : Type} [CommRing R] [Field K]
    [CharZero K] [DecidableEq K] [Algebra R K]
    {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    (H : WeierstrassCurve.Affine R) [H.IsElliptic] (hv : ¬ IsUnit (p:R))
    (a₁ : TraceFrobRelated p 1 H H)
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (b : TraceFrobRelated p 0 H W) (c : TraceFrobRelated p 0 W H) :
    let E := H.map (algebraMap R K)
    let F := (a₁.matrix hv).map (algebraMap R K)
    ∀ (a : AddMonoid.End E.toAffine.Point) (P : Matrix (Fin 2) (Fin 2) K),
      LiftShortAction E a P →
      (∀ [dec : DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
        (u : E.toAffine.FunctionField →ₐ[K] E.toAffine.FunctionField),
        tracePullEval A a u →
        (∃ x : E.toAffine.FunctionField,
          pdPull u (transportGenericForm E.toAffine (1,0)) -
            transportGenericForm E.toAffine (F 0 0,F 0 1) =
              D K E.toAffine.FunctionField x) ∧
        (∃ y : E.toAffine.FunctionField,
          pdPull u (transportGenericForm E.toAffine (0,1)) -
            transportGenericForm E.toAffine (F 1 0,F 1 1) =
              D K E.toAffine.FunctionField y)) →
      ∀ n : ℕ, ∀ w : TraceFrobRelated p n W W,
        P ^ n = traceGauge (-(E.b₂/12)) *
          (c.matrix hv * w.matrix hv * b.matrix hv).map (algebraMap R K) *
          traceGauge (E.b₂/12) := by
  intro E F a P action prim n w
  have once := (u15Recovery057 (K := K) H hv a₁ a P action prim).1
  have mapped : ((a₁.matrix hv) ^ n).map (algebraMap R K) = F ^ n :=
    map_pow (algebraMap R K).mapMatrix (a₁.matrix hv) n
  rw [transport_frob_reference_powers hv a₁ b c n w, mapped]
  exact u15GaugePowers (E.b₂/12) F P once n

#print axioms u15ReferencePowerShort
end Q484.Crystal
