import JActualHeightPDBaseChange
namespace Q484.Crystal
variable {R : Type} [CommRing R]

def actualRowLinear (F : Matrix (Fin 2) (Fin 2) R) : (R × R) →ₗ[R] (R × R) where
  toFun x := (x.1 * F 0 0 + x.2 * F 1 0, x.1 * F 0 1 + x.2 * F 1 1)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' a x := by ext <;> simp [smul_eq_mul] <;> ring

theorem actualRowCoords (L : (R × R) →ₗ[R] (R × R)) (x : R × R) :
    L x = actualRowLinear (traceTransportRowMatrix L) x := by
  rw [traceTransportRowMatrix_apply L x]
  rfl

variable {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
local notation "J" => Ideal.span {(p:R)}
set_option maxHeartbeats 5500000

theorem actualCanonicalPD (H : WeierstrassCurve.Affine R) [H.IsElliptic]
    (hv : ¬ IsUnit (p:R)) (c : TraceFrobRelated p 1 H H) :
    let e := (traceTransportBasis H).equiv
    let G := e.toLinearMap.comp ((actualRowLinear (c.matrix hv)).comp e.symm.toLinearMap)
    ∀ n : ℕ, let S := R ⧸ J^(n+1);
      let A := H.map (Ideal.Quotient.mk (J^(n+1)))
      ∃ N : ℕ, ∃ P : TraceFrobAction (traceTransportPadicPD p S) N A A (p^1),
        ∀ x, (traceCurveExtension H S).map (G x) =
          P.cover.homologyMap P.start P.stop ((traceCurveExtension H S).map x) := by
  intro e G n S A
  obtain ⟨P⟩ := trace_transport_matrix_reduction H H hv 1 c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 n
  refine ⟨_,P,?_⟩
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  let f := algebraMap R S
  let b := (traceTransportBasis A).equiv
  have scalar (z : R × R) : (traceCurveExtension H S).map (e z) =
      b (f z.1, f z.2) := trace_transport_basis_scalar H S z
  have eq : (c.matrix hv).map f = P.matrix :=
    trace_complete_frob_reduce H H hv 1 c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 n _ P
  have hg : G (e y) = e (actualRowLinear (c.matrix hv) y) := by simp [G]
  rw [hg, scalar, scalar]
  apply b.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change _ = P.coords (f y.1, f y.2)
  rw [actualRowCoords P.coords (f y.1, f y.2)]
  change _ = actualRowLinear P.matrix (f y.1, f y.2)
  rw [← eq]
  simp [actualRowLinear]
end Q484.Crystal

