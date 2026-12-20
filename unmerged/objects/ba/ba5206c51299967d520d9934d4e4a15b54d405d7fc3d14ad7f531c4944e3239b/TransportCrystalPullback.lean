import Q484.CrystalFull.TransportLineCrystal
namespace Q484.CrystalFull
open Q484.Crystal Filter
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false

section
variable {R : Type} [CommRing R] {p e : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [IsAdicComplete (Ideal.span {(p:R)}) R]
  {A W : WeierstrassCurve R} [A.IsElliptic] [W.IsElliptic]
local notation "J" => Ideal.span {(p:R)}

def CrystalFrobPullback (p e : ℕ) [Fact p.Prime] [Algebra ℤ_[p] R]
    (A W : WeierstrassCurve R) [A.IsElliptic] [W.IsElliptic]
    (F : Matrix (Fin 2) (Fin 2) R) : Prop :=
  ∀ n N : ℕ, let q := Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))
    ∀ P : TraceFrobAction (traceTransportPadicPD p (R ⧸ (Ideal.span {(p:R)})^(n+1))) N
      (A.map q) (W.map q) (p^e),
    ∀ v, P.cover.homologyMap P.start P.stop ((traceTransportBasis (W.map q)).equiv v) =
      (traceTransportBasis (A.map q)).equiv
        (v.1 * q (F 0 0) + v.2 * q (F 1 0), v.1 * q (F 0 1) + v.2 * q (F 1 1))

theorem crystalFrobPullback_iff (h : TraceFrobRelated p e A W)
    (hv : ¬ IsUnit (p:R)) (F : Matrix (Fin 2) (Fin 2) R) :
    CrystalFrobPullback p e A W F ↔ F = h.matrix hv := by
  constructor
  · intro pull
    apply (trace_transport_complete_frob A W hv e h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).unique
    · intro n N P
      let q := Ideal.Quotient.mk (J^(n+1))
      have coord (v) : P.coords v =
          (v.1 * q (F 0 0) + v.2 * q (F 1 0), v.1 * q (F 0 1) + v.2 * q (F 1 1)) := by
        unfold TraceFrobAction.coords
        simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,pull n N P,LinearEquiv.symm_apply_apply]
        rfl
      ext i j
      fin_cases i <;> fin_cases j <;> simp [TraceFrobAction.matrix,traceTransportRowMatrix,coord,q]
    · exact trace_complete_frob_reduce A W hv e h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  · rintro rfl n N q P v
    have eq : (h.matrix hv).map q = P.matrix :=
      trace_complete_frob_reduce A W hv e h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 n N P
    apply (traceTransportBasis (A.map q)).equiv.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    change P.coords v = (v.1 * ((h.matrix hv).map q) 0 0 + v.2 * ((h.matrix hv).map q) 1 0,
      v.1 * ((h.matrix hv).map q) 0 1 + v.2 * ((h.matrix hv).map q) 1 1)
    rw [eq]
    exact traceTransportRowMatrix_apply P.coords v
end
#print axioms crystalFrobPullback_iff
end Q484.CrystalFull
